theory Validation
  imports "Solana_rBPF.Interpreter" "Solana_rBPF.verifier" "Solana_rBPF.Disassembler"
    "HOL-Library.Code_Target_Numeral"
begin

definition version :: "integer \<Rightarrow> SBPFV option" where
"version n = sbpf_version (int_of_integer n)"

definition bytes :: "integer list \<Rightarrow> bpf_bin" where
"bytes l = int_to_u8_list (map int_of_integer l)"

definition accepted :: "SBPFV \<Rightarrow> bpf_bin \<Rightarrow> bool" where
"accepted v prog = verifier prog v Map.empty False"

(* Compare the disassembler with the fetch/decode path, allowing unused fields
   to be zeroed on reassembly. LDDW consumes two slots. *)
definition slot :: "bpf_bin \<Rightarrow> nat \<Rightarrow> ebpf_binary" where
"slot prog pc = (let b = drop (pc * INSN_SIZE) prog in
  \<lparr>bpf_opc = hd b, bpf_dst = ucast (b!1), bpf_src = ucast (b!1 >> 4),
   bpf_off = scast (Option.the (u16_of_u8_list (take 2 (drop 2 b)))),
   bpf_imm = scast (Option.the (u32_of_u8_list (take 4 (drop 4 b))))\<rparr>)"

fun decoded :: "SBPFV \<Rightarrow> bpf_bin \<Rightarrow> nat \<Rightarrow> ebpf_asm \<Rightarrow> bool" where
"decoded v prog pc [] = (pc * INSN_SIZE = length prog)" |
"decoded v prog pc (i#is) = (bpf_find_instr v pc prog = Some i \<and>
  decoded v prog (if is_lddw_imm i then pc + 2 else pc + 1) is)"

definition check_encoding :: "SBPFV \<Rightarrow> bpf_bin \<Rightarrow> bool" where
"check_encoding v prog = (case disassemble_sbpf v (map (slot prog) [0..<length prog div INSN_SIZE]) of
  None \<Rightarrow> False | Some asm \<Rightarrow> decoded v prog 0 asm \<and>
    (case assemble_sbpf v asm of None \<Rightarrow> False | Some bs \<Rightarrow> disassemble_sbpf v bs = Some asm))"

definition initial :: "SBPFV \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list \<Rightarrow>
    (integer \<times> integer) list \<Rightarrow> bpf_state" where
"initial v fuel r0 r2 input funcs = (
  let rs = init_reg_map(BR0 := of_int (int_of_integer r0), BR1 := MM_INPUT_START,
                        BR2 := of_int (int_of_integer r2), BR10 := initial_frame_pointer v);
      m = (\<lambda>a. u8_list_to_mem (bytes input) (a - MM_INPUT_START));
      fm = map_of (map (\<lambda>(k,p). (of_int (int_of_integer k), of_int (int_of_integer p))) funcs)
  in BPF_OK 0 rs m init_stack_state v fm 0 (of_int (int_of_integer fuel)))"

(* The upstream test loader registers SyscallGatherBytes. *)
definition callbacks :: "integer \<Rightarrow> syscall_map" where
"callbacks key = Map.empty(of_int (int_of_integer key) \<mapsto> (\<lambda>rs m.
  Some (or (rs BR1 << 32) (or (rs BR2 << 24) (or (rs BR3 << 16)
    (or (rs BR4 << 8) (rs BR5)))), m)))"

definition snapshot :: "bpf_state \<Rightarrow> integer list" where
"snapshot st = (case st of BPF_OK pc rs _ _ _ _ _ _ \<Rightarrow>
    map (\<lambda>x. integer_of_int (uint x)) (map rs [BR0, BR1, BR2, BR3, BR4, BR5, BR6, BR7, BR8, BR9, BR10] @ [pc])
  | _ \<Rightarrow> [])"

definition advance :: "bpf_bin \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bpf_state \<Rightarrow> bpf_state" where
"advance prog base key st = (case st of BPF_OK pc rs m ss v fm cu limit \<Rightarrow>
  (if cu \<ge> limit then BPF_EFlag else case bpf_find_instr v (unat pc) prog of
     None \<Rightarrow> BPF_EFlag | Some i \<Rightarrow>
       step (length prog) pc i rs m ss v fm (callbacks key) (of_int (int_of_integer base)) cu limit)
  | _ \<Rightarrow> BPF_Err)"

definition execute :: "bpf_bin \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bpf_state \<Rightarrow> bpf_state" where
"execute prog base key fuel st = bpf_interp (Suc (nat (int_of_integer fuel))) prog st
    (callbacks key) (of_int (int_of_integer base))"

definition outcome :: "bpf_state \<Rightarrow> integer option" where
"outcome st = (case st of BPF_Success r \<Rightarrow> Some (integer_of_int (uint r)) |
    BPF_EFlag \<Rightarrow> Some (-1) | _ \<Rightarrow> None)"

export_code version bytes accepted check_encoding initial snapshot advance execute outcome
  in OCaml module_name Model file_prefix model
end
