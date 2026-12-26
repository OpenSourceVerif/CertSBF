section \<open> Verifier of Solana rBPF \<close>

theory verifier
imports
  Main
  rBPFCommType rBPFSyntax rBPFDecoder
  ebpf rustCommType vm
begin

(*
datatype VerifierError =
    ProgramLengthNotMultiple
  | NoProgram
  | DivisionByZero (* usize *)
  | UnsupportedLEBEArgument (*usize *)
  | LDDWCannotBeLast
  | IncompleteLDDW (*usize *)
  | InfiniteLoop (*usize *)
  | JumpOutOfCode (* usize usize *)
  | JumpToMiddleOfLDDW (* usize usize *)
  | InvalidSourceRegister (*usize *)
  | CannotWriteR10 (*usize *)
  | InvalidDestinationRegister (*usize *)
  | UnknownOpCode (* u8 usize *)
  | ShiftWithOverflow  (* u64 u64 usize *)
  | InvalidRegister (*usize *)
  | InvalidFunction (*usize *) *)

definition check_prog_len :: "bpf_bin \<Rightarrow> bool" where
"check_prog_len prog = (
  if (length prog) mod INSN_SIZE \<noteq> 0 then
    False
  else if length prog = 0 then
    False
  else
    True
)"

definition check_imm_nonzero :: "snd_op \<Rightarrow> bool" where
" check_imm_nonzero sop = (
    case sop of
    SOImm i \<Rightarrow> if i = 0 then False else True |
    SOReg _ \<Rightarrow> True
)"

definition check_jmp_offset :: "bpf_bin \<Rightarrow> off_ty \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
"check_jmp_offset l off pc len = (
  let target = int pc + 1 + sint off in
    0 \<le> target \<and> nat target < len \<and> l ! (nat target * INSN_SIZE) \<noteq> 0
)"

definition check_load_dw :: "bpf_bin \<Rightarrow> nat \<Rightarrow> bool" where
"check_load_dw l insn_ptr = (
  if (insn_ptr+1)* INSN_SIZE \<ge> length l then
    False
  else
    l!((insn_ptr+1)* INSN_SIZE) = 0
)"

definition verify_one :: "bpf_instruction \<Rightarrow> bpf_bin \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> SBPFV \<Rightarrow>
 func_map \<Rightarrow> bool \<Rightarrow> bool" where
"verify_one insn l insn_ptr len sbpf_version fr reject_unregistered_static_syscalls = (
  case insn of
  BPF_LD_IMM  dst i1 i2    \<Rightarrow> (
    if sbpf_version \<noteq> V2 then
      check_load_dw l insn_ptr
    else
      False) |

  BPF_LDX _ _ _ _ \<Rightarrow> True |

  BPF_ST  _ _ _ _  \<Rightarrow> True |

  BPF_ADD_STK i \<Rightarrow> manual_stack_frame_bump sbpf_version \<and> and i 63 = 0 |

  BPF_ALU bop dst sop \<Rightarrow> (
    case bop of
    BPF_MUL \<Rightarrow> if sbpf_version \<noteq> V2 then True else False |

    BPF_DIV \<Rightarrow> if sbpf_version \<noteq> V2 then check_imm_nonzero sop
               else False |
    BPF_MOD \<Rightarrow> if sbpf_version \<noteq> V2 then check_imm_nonzero sop
               else False |

    BPF_LSH \<Rightarrow> (
      case sop of
      SOImm i \<Rightarrow> if 0 \<le> i \<and> i < 32 then True else False |
      SOReg _ \<Rightarrow> True) |
    BPF_RSH \<Rightarrow>  (
      case sop of
      SOImm i \<Rightarrow> if 0 \<le> i \<and> i < 32 then True else False |
      SOReg _ \<Rightarrow> True) |
    BPF_ARSH \<Rightarrow> (
      case sop of
      SOImm i \<Rightarrow> if 0 \<le> i \<and> i < 32 then True else False |
      SOReg _ \<Rightarrow> True) |
    _ \<Rightarrow> True
  ) |

  BPF_NEG32_REG _ \<Rightarrow> if sbpf_version \<noteq> V2 then True else False |

  BPF_LE dst i \<Rightarrow>
    if sbpf_version \<noteq> V2 then
      if i = 16 \<or> i = 32 \<or> i = 64 then True
      else False
    else False |

  BPF_BE dst i \<Rightarrow> if i = 16 \<or> i = 32 \<or> i = 64 then True
                  else False |

  BPF_ALU64 bop dst sop \<Rightarrow> (
    case bop of
    BPF_MUL \<Rightarrow> if sbpf_version \<noteq> V2 then True else False |

    BPF_DIV \<Rightarrow> if sbpf_version \<noteq> V2 then check_imm_nonzero sop
               else False |
    BPF_MOD \<Rightarrow> if sbpf_version \<noteq> V2 then check_imm_nonzero sop
               else False |

    BPF_LSH \<Rightarrow> (
      case sop of
      SOImm i \<Rightarrow> if 0 \<le> i \<and> i < 64 then True else False |
      SOReg _ \<Rightarrow> True) |
    BPF_RSH \<Rightarrow>  (
      case sop of
      SOImm i \<Rightarrow> if 0 \<le> i \<and> i < 64 then True else False |
      SOReg _ \<Rightarrow> True) |
    BPF_ARSH \<Rightarrow> (
      case sop of
      SOImm i \<Rightarrow> if 0 \<le> i \<and> i < 64 then True else False |
      SOReg _ \<Rightarrow> True) |
    _ \<Rightarrow> True
  ) |

  BPF_NEG64_REG _ \<Rightarrow> if sbpf_version \<noteq> V2 then True else False |

  BPF_HOR64_IMM _ _ \<Rightarrow> if sbpf_version = V2 then True else False |

  BPF_PQR     pop dst sop \<Rightarrow> if enable_pqr sbpf_version then (
    case pop of
    BPF_UDIV \<Rightarrow> check_imm_nonzero sop |
    BPF_UREM \<Rightarrow> check_imm_nonzero sop |
    BPF_SDIV \<Rightarrow> check_imm_nonzero sop |
    BPF_SREM \<Rightarrow> check_imm_nonzero sop |
    _ \<Rightarrow> True
  ) else False |

  BPF_PQR64   pop dst sop \<Rightarrow> if enable_pqr sbpf_version then (
    case pop of
    BPF_UDIV \<Rightarrow> check_imm_nonzero sop |
    BPF_UREM \<Rightarrow> check_imm_nonzero sop |
    BPF_SDIV \<Rightarrow> check_imm_nonzero sop |
    BPF_SREM \<Rightarrow> check_imm_nonzero sop |
    _ \<Rightarrow> True
  ) else False |

  BPF_PQR2 pop2 dst sop \<Rightarrow> enable_pqr sbpf_version |

  BPF_JA off \<Rightarrow> check_jmp_offset l off insn_ptr len |
  BPF_JUMP cop dst sop off \<Rightarrow> check_jmp_offset l off insn_ptr len |
  BPF_JUMP32 cop dst sop off \<Rightarrow>
    enable_jmp32 sbpf_version \<and> check_jmp_offset l off insn_ptr len |
  BPF_CALL_IMM src i \<Rightarrow>
    (static_syscalls sbpf_version \<and> reject_unregistered_static_syscalls \<and> src = BR0
      \<longrightarrow> fr (ucast i) \<noteq> None) |
  BPF_CALL_REG reg i \<Rightarrow>
    (if sbpf_version = V2 \<or> callx_uses_dst_reg sbpf_version
     then reg \<noteq> BR10 else i < 10) |

  BPF_EXIT \<Rightarrow> True
)"

definition is_store :: "bpf_instruction \<Rightarrow> bool" where
"is_store ins = (
  case ins of
  BPF_ST _ _ _ _ \<Rightarrow> True |
  _ \<Rightarrow> False
)"

definition is_lddw_imm :: "bpf_instruction \<Rightarrow> bool" where
"is_lddw_imm ins = (
  case ins of
  BPF_LD_IMM _ _ _ \<Rightarrow> True |
  _ \<Rightarrow> False
)"

definition check_registers :: "bpf_bin \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> SBPFV \<Rightarrow> bool" where
"check_registers l store pc sbpf_version = (
  let op = l!(pc*INSN_SIZE) in
  let reg = l!(pc*INSN_SIZE + 1) in
  let dst = unsigned_bitfield_extract_u8 0 4 reg in
  let src = unsigned_bitfield_extract_u8 4 4 reg in
    src \<le> 10 \<and> (dst < 10 \<or> (dst = 10 \<and>
      (store \<or> (manual_stack_frame_bump sbpf_version \<and> op = 0x07))))
)"

fun verifier_aux :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bpf_bin \<Rightarrow> SBPFV \<Rightarrow>
 func_map \<Rightarrow> bool \<Rightarrow> bool" where
"verifier_aux fuel pc len l sv fr reject_unregistered_static_syscalls = (
  if pc = len then True else
  case fuel of
  0 \<Rightarrow> False |
  Suc n \<Rightarrow> (
    case bpf_find_instr sv pc l of
    None \<Rightarrow> False |
    Some ins \<Rightarrow>
      verify_one ins l pc len sv fr reject_unregistered_static_syscalls \<and>
      check_registers l (is_store ins) pc sv \<and>
      verifier_aux n (if is_lddw_imm ins then pc + 2 else pc + 1)
        len l sv fr reject_unregistered_static_syscalls
    )
)"

definition verifier :: "bpf_bin \<Rightarrow> SBPFV \<Rightarrow> func_map \<Rightarrow> bool \<Rightarrow> bool" where
"verifier l sbpf_version fr reject_unregistered_static_syscalls = (
  if check_prog_len l then
    verifier_aux (length l div INSN_SIZE) 0 (length l div INSN_SIZE) l sbpf_version fr reject_unregistered_static_syscalls
  else
    False
)"

end