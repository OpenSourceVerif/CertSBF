use rand::{rngs::StdRng, Rng, SeedableRng};
use serde_json::json;
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    assembler::assemble,
    disassembler::disassemble_instruction,
    ebpf::*,
    elf::Executable,
    error::ProgramResult,
    memory_region::MemoryRegion,
    program::{BuiltinProgram, FunctionRegistry, SBPFVersion},
    test_syscalls::{SyscallGatherBytes, SyscallMemFrob},
    test_utils::*,
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, EbpfVm, ExecutionMode},
};
use std::{env, sync::Arc};

mod memory;

const FROB: &str = "bpf_mem_frob";
const BUDGET: u64 = 256;
const GATHER: &str = "bpf_gather_bytes";
type Loader = Arc<BuiltinProgram<TestContextObject>>;

fn loader(v: SBPFVersion) -> Loader {
    let mut loader = BuiltinProgram::new_loader(Config {
        enabled_sbpf_versions: v..=v,
        ..Config::default()
    });
    loader
        .register_definition::<SyscallGatherBytes>(GATHER)
        .unwrap();
    loader.register_definition::<SyscallMemFrob>(FROB).unwrap();
    Arc::new(loader)
}

// Emit the reference trace before each instruction, including the final EXIT.
fn emit(exe: &Executable<TestContextObject>, name: &str, input: &[u8], r0: u64, r2: u64) -> bool {
    emit_with_memory(exe, name, input, r0, r2, memory::Layout::input(input.len()))
}

fn emit_with_memory(
    exe: &Executable<TestContextObject>,
    name: &str,
    input: &[u8],
    r0: u64,
    r2: u64,
    layout: memory::Layout,
) -> bool {
    let v = exe.get_sbpf_version();
    let (base, program) = exe.get_text_bytes();
    let valid = exe.verify::<RequisiteVerifier>().is_ok();
    let mut case = json!({"name": name, "version": v as u8, "program": program, "valid": valid});
    if valid {
        let mut data = input.to_vec();
        let mut copy = vec![0xa5; input.len()];
        let mut stack = AlignedMemory::zero_filled(exe.get_config().stack_size());
        let mut heap = AlignedMemory::zero_filled(layout.heap);
        let mut ctx = TestContextObject::new(layout.budget);
        case["input"] = json!(input);
        case["regions"] = json!(layout.regions);
        case["heap"] = json!(layout.heap);
        case["handler"] = json!(layout.handler);
        case["cost"] = json!(layout.cost);
        let backing = solana_sbpf::memory_region::HostMemoryObject::host(&raw mut *data);
        let regions = layout.views(backing);
        ctx.memory_mapping = match create_memory_mapping(exe, &mut stack, &mut heap, regions) {
            Ok(mapping) => mapping,
            Err(e) => {
                case["init_error"] = memory::error(e);
                println!("{case}");
                return valid;
            }
        };
        let calls = layout.install(&mut ctx, backing, &mut copy);
        let mut vm = EbpfVm::new(exe.get_loader().clone(), v, &mut ctx, stack.len());
        vm.registers[1] = MM_INPUT_START;
        vm.registers[0] = r0;
        vm.registers[2] = r2;
        let mut frames = vec![CallFrame::default(); exe.get_config().max_call_depth];
        let (cu, result) = vm.execute_program(exe, &mut ExecutionMode::Interpreted, &mut frames);
        let mut functions: Vec<_> = exe
            .get_function_registry()
            .iter()
            .map(|(key, (_, pc))| (key, pc))
            .collect();
        functions.sort_unstable();
        case["functions"] = json!(functions);
        case["gather"] = json!(hash_symbol_name(GATHER.as_bytes()));
        case["base"] = json!(base);
        case["frob"] = json!(hash_symbol_name(FROB.as_bytes()));
        case["budget"] = json!(layout.budget);
        case["cu"] = json!(cu);
        case["r0"] = json!(r0);
        case["r2"] = json!(r2);
        case["trace"] = json!(vm.register_trace);
        case["calls"] = json!(calls.get());
        case["views"] = json!(ctx
            .memory_mapping
            .get_regions()
            .iter()
            .filter(|r| r.vm_addr_range().start >= MM_INPUT_START && !r.is_empty())
            .map(|r| (
                r.vm_addr_range().start,
                r.len(),
                r.host_buffer().is_mutable()
            ))
            .collect::<Vec<_>>());
        drop(ctx);
        case["after"] = json!(data);
        if layout.handler == 3 || layout.handler == 4 {
            case["copy"] = json!(copy);
        }
        if layout.heap > 0 {
            case["heap_after"] = json!(heap.as_slice());
        }
        if let Some(off) = layout.stack {
            case["stack"] = json!([off, &stack.as_slice()[off..off + 8]]);
        }
        match result {
            ProgramResult::Ok(value) => case["result"] = json!(value),
            ProgramResult::Err(e) => case["error"] = memory::error(e),
        }
    }
    println!("{case}");
    valid
}

fn ins(opc: u8, dst: u8, src: u8, off: i16, imm: i64) -> Insn {
    Insn {
        opc,
        dst,
        src,
        off,
        imm,
        ..Insn::default()
    }
}

fn memory_ops(v: SBPFVersion) -> ([u8; 4], [u8; 4], [u8; 4]) {
    let moved = v.move_memory_instruction_classes();
    if moved {
        (
            [LD_1B_REG, LD_2B_REG, LD_4B_REG, LD_8B_REG],
            [ST_1B_IMM, ST_2B_IMM, ST_4B_IMM, ST_8B_IMM],
            [ST_1B_REG, ST_2B_REG, ST_4B_REG, ST_8B_REG],
        )
    } else {
        (
            [LD_B_REG, LD_H_REG, LD_W_REG, LD_DW_REG],
            [ST_B_IMM, ST_H_IMM, ST_W_IMM, ST_DW_IMM],
            [ST_B_REG, ST_H_REG, ST_W_REG, ST_DW_REG],
        )
    }
}

fn micro(v: SBPFVersion, loader: &Loader, op: u8, rng: &mut StdRng) -> bool {
    let mut functions = FunctionRegistry::default();
    let mut r2 = rng.gen();
    let imm = rng.gen::<i32>() as i64;
    let (loads, stores, store_regs) = memory_ops(v);
    let exit = ins(EXIT, 0, 0, 0, 0);
    let mut suffix = vec![exit.clone()];
    let first = match op {
        LD_DW_IMM => {
            suffix.insert(0, ins(0, 0, 0, 0, rng.gen::<i32>() as i64));
            ins(op, 0, 0, 0, imm)
        }
        CALL_IMM | CALL_REG => {
            suffix.extend([ins(ADD64_IMM, 0, 0, 0, 1), exit]);
            if op == CALL_IMM {
                if v.static_syscalls() {
                    ins(op, 0, 1, 0, 1)
                } else {
                    functions.register_function(2, "callee", 2).unwrap();
                    ins(op, 0, 0, 0, 2)
                }
            } else {
                r2 = MM_BYTECODE_START + 2 * INSN_SIZE as u64;
                if v.callx_uses_src_reg() {
                    ins(op, 0, 2, 0, 0)
                } else if v.callx_uses_dst_reg() {
                    ins(op, 2, 0, 0, 0)
                } else {
                    ins(op, 0, 0, 0, 2)
                }
            }
        }
        // EXIT ignores the immediate, including non-canonical encodings.
        EXIT => ins(EXIT, 0, 0, 0, 1),
        LE | BE => {
            suffix = vec![ins(op, 0, 0, 0, 32), ins(op, 0, 0, 0, 16), exit];
            ins(op, 0, 0, 0, 64)
        }
        _ if loads.contains(&op) => ins(op, 0, 1, 1, 0),
        _ if stores.contains(&op) || store_regs.contains(&op) => {
            // Read back the store so its effects are visible in the register trace.
            suffix.insert(0, ins(loads[3], 0, 1, 1, 0));
            if store_regs.contains(&op) {
                ins(op, 1, 2, 1, 0)
            } else {
                ins(op, 1, 0, 1, imm)
            }
        }
        _ => {
            let jump = op & BPF_CLS_MASK == BPF_JMP64
                || (v.enable_jmp32() && op & BPF_CLS_MASK == BPF_JMP32);
            if jump {
                suffix.insert(0, ins(MOV64_IMM, 0, 0, 0, 42));
            }
            let k = match op {
                LSH32_IMM | RSH32_IMM | ARSH32_IMM => imm & 31,
                LSH64_IMM | RSH64_IMM | ARSH64_IMM => imm & 63,
                NEG32 | NEG64 | JA => 0,
                _ => {
                    if imm == 0 {
                        1
                    } else {
                        imm
                    }
                }
            };
            if op & BPF_X == 0 {
                ins(op, 0, 0, jump as i16, k)
            } else {
                ins(op, 0, 2, jump as i16, 0)
            }
        }
    };
    let program: Vec<_> = std::iter::once(first)
        .chain(suffix)
        .flat_map(|i| i.to_array())
        .collect();
    let exe = Executable::from_text_bytes(&program, loader.clone(), v, functions).unwrap();
    let mut i = get_insn(&program, 0);
    if op == LD_DW_IMM && !v.disable_lddw() {
        augment_lddw_unchecked(&program, &mut i);
    }
    let name = disassemble_instruction(
        &i,
        0,
        &Default::default(),
        exe.get_function_registry(),
        loader,
        v,
    );
    let mnemonic = name.split_whitespace().next().unwrap();
    let valid = emit(&exe, mnemonic, &rng.gen::<[u8; 16]>(), rng.gen(), r2);
    assert_eq!(valid, mnemonic != "unknown", "{v:?} {op:#04x} {name}");
    valid
}

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap();
    let extra: usize = args.next().unwrap_or_else(|| "0".into()).parse().unwrap();
    let seed = args.next().unwrap_or_else(|| "0".into()).parse().unwrap();
    let mut rng = StdRng::seed_from_u64(seed);
    let mut accepted = Vec::new();
    for &v in SBPFVersion::ALL {
        let loader = loader(v);
        match mode.as_str() {
            "micro" => {
                let start = accepted.len();
                for op in 0..=255 {
                    if micro(v, &loader, op, &mut rng) {
                        accepted.push((v, op));
                    }
                }
                eprintln!("{v:?}: {} opcodes executed", accepted.len() - start);
            }
            "macro" => {
                let run = |name: &str, asm: &str, input: &[u8]| {
                    let exe = assemble(asm, loader.clone()).unwrap();
                    assert!(emit(&exe, name, input, 0, 0), "{v:?} {name}");
                };
                for (name, asm) in [("port80", PROG_TCP_PORT_80), ("sack", TCP_SACK_ASM)] {
                    let asm = if v.manual_stack_frame_bump() {
                        asm
                    } else {
                        asm.split_once("add64 r10, 0").unwrap().1
                    };
                    run(name, asm, &TCP_SACK_MATCH);
                    run(name, asm, &TCP_SACK_NOMATCH);
                }
                run(
                    "syscall",
                    "mov64 r2, 17\nmov64 r5, 3\nsyscall bpf_gather_bytes\nexit",
                    &[0],
                );
                run(
                    "loop",
                    "mov64 r0, 4\nadd64 r0, -1\njne r0, 0, -2\nexit",
                    &[0],
                );
            }
            "memory" => memory::cases(v, &loader, &mut rng, extra),
            _ => panic!("expected micro, macro or memory"),
        }
    }
    if mode != "micro" {
        return;
    }
    for _ in 0..extra {
        let (v, op) = accepted[rng.gen_range(0..accepted.len())];
        assert!(micro(v, &loader(v), op, &mut rng));
    }
}
