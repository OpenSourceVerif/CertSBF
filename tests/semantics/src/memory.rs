use super::*;
use solana_sbpf::{
    error::EbpfError,
    memory_region::{AccessType, HostBuffer, HostMemoryObject},
    vm::ContextObject,
};
use std::{cell::Cell, rc::Rc};

pub fn error(e: EbpfError) -> serde_json::Value {
    use EbpfError::*;
    match e {
        InvalidMemoryRegion(i) => json!([1, i]),
        AccessViolation(kind, addr, n, name) => {
            let region = [
                "unallocated",
                "program",
                "stack",
                "heap",
                "input",
                "allocated",
            ]
            .iter()
            .position(|&s| s == name)
            .unwrap();
            json!([2, (kind == AccessType::Store) as u8, addr, n, region])
        }
        StackAccessViolation(kind, addr, n, frame) => {
            json!([3, (kind == AccessType::Store) as u8, addr, n, frame])
        }
        ExceededMaxInstructions => json!([4]),
        DivideByZero => json!([5]),
        DivideOverflow => json!([6]),
        UnsupportedInstruction => json!([7]),
        InvalidInstruction => json!([8]),
        ExecutionOverrun => json!([9]),
        CallDepthExceeded => json!([10]),
        CallOutsideTextSegment => json!([11]),
        SyscallError(_) => json!([12]),
        _ => panic!("unmodeled error {e:?}"),
    }
}

pub struct Layout {
    pub regions: Vec<(u64, usize, usize, bool)>,
    pub heap: usize,
    pub stack: Option<usize>,
    pub handler: u8,
    pub cost: u64,
    pub budget: u64,
}

impl Layout {
    pub fn input(n: usize) -> Self {
        Self {
            regions: vec![(MM_INPUT_START, 0, n, true)],
            heap: 0,
            stack: None,
            handler: 0,
            cost: 0,
            budget: BUDGET,
        }
    }

    pub fn views(&self, data: HostBuffer) -> Vec<MemoryRegion> {
        self.regions
            .iter()
            .map(|&(addr, off, n, writable)| {
                let mut r = MemoryRegion::new(data.get(off..off + n).unwrap(), addr);
                if !writable {
                    r.make_immutable();
                }
                r
            })
            .collect()
    }

    pub fn install(
        &self,
        ctx: &mut TestContextObject,
        data: HostBuffer,
        copy: &mut [u8],
    ) -> Rc<Cell<usize>> {
        let calls = Rc::new(Cell::new(0));
        let counter = calls.clone();
        let (handler, cost) = (self.handler, self.cost);
        let target = (&raw mut *copy).host();
        ctx.access_violation_handler = Some(Box::new(move |ctx, r, limit, kind, a, n| {
            counter.set(counter.get() + 1);
            ctx.consume(cost);
            let len = r.len();
            let size = a.saturating_sub(r.vm_addr_range().start).saturating_add(n);
            // Both allocations live until after the mapping is dropped. Only the
            // input view is redirected, and all slices stay within these allocations.
            if r.vm_addr_range().start != MM_INPUT_START {
                return;
            }
            unsafe {
                match handler {
                    1 if size <= limit && size <= data.len() as u64 => {
                        r.redirect(data.get(0..size as usize).unwrap())
                    }
                    2 => r.redirect(data.get(0..len).unwrap()),
                    3 => r.redirect(target),
                    4 if kind == AccessType::Store => {
                        std::ptr::copy_nonoverlapping(
                            data.ptr() as *const u8,
                            target.ptr_mut() as *mut u8,
                            data.len(),
                        );
                        r.redirect(target.get(0..len).unwrap());
                    }
                    _ => {}
                }
            }
        }));
        calls
    }
}

pub fn cases(v: SBPFVersion, loader: &Loader, rng: &mut StdRng, extra: usize) {
    let input = rng.gen::<[u8; 16]>();
    let value = rng.gen();
    let (ld, imm, st) = memory_ops(v);
    let run = |name: &str, layout: Layout, addr, code: Vec<Insn>| {
        let bytes: Vec<_> = code
            .into_iter()
            .chain([ins(EXIT, 0, 0, 0, 0)])
            .flat_map(|i| i.to_array())
            .collect();
        let exe =
            Executable::from_text_bytes(&bytes, loader.clone(), v, FunctionRegistry::default())
                .unwrap();
        assert!(
            emit_with_memory(&exe, name, &input, value, addr, layout),
            "{v:?} {name}"
        );
    };
    let base = MM_INPUT_START;
    let normal = || Layout::input(16);
    let read = |i: usize| ins(ld[i], 0, 2, 0, 0);
    let write = |i: usize| ins(st[i], 2, 0, 0, 0);
    let ro = if v.enable_lower_rodata_vaddr() {
        MM_RODATA_START
    } else {
        MM_BYTECODE_START
    };
    for i in 0..4 {
        let n = 1 << i;
        let end = base + 16 - n;
        run("last byte", normal(), end, vec![write(i), read(i)]);
        run("overrun", normal(), end + 1, vec![read(i)]);
        run("failed store", normal(), end + 1, vec![write(i)]);
        run(
            "negative offset",
            normal(),
            base + 2,
            vec![ins(imm[i], 2, 0, -1, -2), ins(ld[i], 0, 2, -1, 0)],
        );
        run("rodata", normal(), ro, vec![read(i)]);
        run("immutable", normal(), ro, vec![write(i)]);
        run(
            "heap",
            Layout {
                heap: 16,
                ..normal()
            },
            MM_HEAP_START + 1,
            vec![write(i), read(i)],
        );
        let top = loader.get_config().stack_size();
        run(
            "stack",
            Layout {
                stack: Some(top - 8),
                ..normal()
            },
            MM_STACK_START + top as u64 - 8,
            vec![write(i), read(i)],
        );
    }
    let readonly = || Layout {
        regions: vec![(base, 0, 16, false)],
        ..normal()
    };
    for handler in 0..=4 {
        let mut layout = if handler == 1 {
            Layout::input(4)
        } else {
            readonly()
        };
        layout.handler = handler;
        layout.cost = 3;
        run("retry", layout, base + 5, vec![write(2), read(2)]);
    }
    run(
        "grow load",
        Layout {
            handler: 1,
            cost: 2,
            ..Layout::input(4)
        },
        base + 5,
        vec![read(2)],
    );
    run(
        "failed retry",
        Layout {
            handler: 2,
            cost: 3,
            ..readonly()
        },
        base + 15,
        vec![write(2)],
    );
    run(
        "meter",
        Layout {
            handler: 2,
            cost: 3,
            budget: 4,
            ..readonly()
        },
        base,
        vec![write(2), read(2)],
    );
    run("stack fault", normal(), MM_STACK_START - 1, vec![read(0)]);
    run("unmapped", normal(), u64::MAX, vec![read(3)]);
    run(
        "alias",
        Layout {
            regions: vec![(base, 0, 16, true), (base + MM_REGION_SIZE, 1, 8, true)],
            ..normal()
        },
        base + MM_REGION_SIZE,
        vec![write(3), ins(ld[3], 0, 1, 1, 0)],
    );
    let adjacent = || Layout {
        regions: vec![(base, 0, 8, true), (base + 8, 8, 8, true)],
        ..normal()
    };
    run("adjacent", adjacent(), base + 8, vec![write(3), read(3)]);
    run("cross region", adjacent(), base + 6, vec![write(2)]);
    run(
        "overlap",
        Layout {
            regions: vec![(base, 0, 9, true), (base + 8, 8, 8, true)],
            ..normal()
        },
        base,
        vec![read(0)],
    );
    run(
        "misaligned slot",
        Layout {
            regions: vec![(base + 1, 0, 8, true)],
            ..normal()
        },
        base,
        vec![read(0)],
    );
    let frob = assemble("syscall bpf_mem_frob\nexit", loader.clone()).unwrap();
    for layout in [normal(), readonly()] {
        assert!(emit_with_memory(&frob, "memfrob", &input, value, 7, layout));
    }
    for _ in 0..extra {
        let i = rng.gen_range(0..4);
        let a = base - 2 + rng.gen_range(0..21);
        let layout = Layout {
            handler: rng.gen_range(0..=2),
            cost: rng.gen_range(0..4),
            ..Layout::input(rng.gen_range(1..=16))
        };
        run(
            "random",
            layout,
            a,
            if rng.gen() {
                vec![read(i)]
            } else {
                vec![write(i), read(i)]
            },
        );
    }
}
