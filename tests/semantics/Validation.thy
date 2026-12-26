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

abbreviation number :: "integer \<Rightarrow> nat" where
"number x \<equiv> nat (int_of_integer x)"

abbreviation word64 :: "integer \<Rightarrow> u64" where
"word64 x \<equiv> of_int (int_of_integer x)"

abbreviation num :: "nat \<Rightarrow> integer" where
"num x \<equiv> integer_of_int (int x)"

abbreviation uint64 :: "u64 \<Rightarrow> integer" where
"uint64 x \<equiv> integer_of_int (uint x)"

fun error_detail :: "ebpf_error \<Rightarrow> integer list" where
"error_detail (InvalidMemoryRegion i) = [1, num i]" |
"error_detail (AccessViolation k a n r) = [2, if k = Store then 1 else 0, uint64 a, num n,
  case r of Unallocated \<Rightarrow> 0 | Program \<Rightarrow> 1 | Stack \<Rightarrow> 2 | Heap \<Rightarrow> 3 | Input \<Rightarrow> 4 | Allocated \<Rightarrow> 5]" |
"error_detail (StackAccessViolation k a n i) =
  [3, if k = Store then 1 else 0, uint64 a, num n, integer_of_int i]" |
"error_detail ExceededMaxInstructions = [4]" |
"error_detail DivideByZero = [5]" |
"error_detail DivideOverflow = [6]" |
"error_detail UnsupportedInstruction = [7]" |
"error_detail InvalidInstruction = [8]" |
"error_detail ExecutionOverrun = [9]" |
"error_detail CallDepthExceeded = [10]" |
"error_detail CallOutsideTextSegment = [11]" |
"error_detail SyscallError = [12]"

(* SyscallMemFrob maps the whole buffer before writing. No recovery callback. *)
definition memfrob :: syscall where
"memfrob h rs t = (
  let n = unat (rs BR2); m = memory t
  in if n = 0 then (Ok 0,t) else
    case map_memory m Store (rs BR1) n of None \<Rightarrow> (Err SyscallError,t)
    | Some buf \<Rightarrow> (let k = buffer_block buf; off = of_nat (buffer_offset buf)
       in case RBT.lookup (blocks m) k of None \<Rightarrow> (Err SyscallError,t)
        | Some b \<Rightarrow> (let b' = update_bytes b off n
                           (\<lambda>i. map_option (\<lambda>x. xor x 42) (block_mem b i))
                    in (Ok 0,t\<lparr>memory := m\<lparr>blocks := RBT.insert k b' (blocks m)\<rparr>\<rparr>))))"

definition callbacks :: "integer \<Rightarrow> integer \<Rightarrow> syscall_map" where
"callbacks gather frob = Map.empty(
  of_int (int_of_integer gather) \<mapsto> (\<lambda>h rs t.
    (Ok (or (rs BR1 << 32) (or (rs BR2 << 24) (or (rs BR3 << 16)
        (or (rs BR4 << 8) (rs BR5))))), t)),
  of_int (int_of_integer frob) \<mapsto> memfrob)"

definition metered_handler :: "u64 \<Rightarrow> access_violation_handler \<Rightarrow> access_violation_handler" where
"metered_handler cost h r limit kind a n s = h r limit kind a n (consume cost s)"

definition resize_handler :: access_violation_handler where
"resize_handler r limit kind a n s = (
  let new_len = unat (a - vm_addr r) + n;
      candidate = redirect r (host_block r) (host_offset r) new_len (mutable_len r > 0)
  in if vm_addr r \<le> a \<and> region_len r < new_len \<and> new_len \<le> limit \<and>
        valid_region (blocks (memory s)) candidate then (candidate,s)
     else (r,s))"

definition writable_handler :: access_violation_handler where
"writable_handler r limit kind a n s = (r\<lparr>mutable_len := region_len r\<rparr>,s)"

definition redirect_handler :: "block_id \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> access_violation_handler" where
"redirect_handler k off new_len r limit kind a n s = (redirect r k off new_len True,s)"

text \<open>Copying a persistent tree shares its contents until the first update.\<close>
definition copy_on_write :: "block_id \<Rightarrow> access_violation_handler" where
"copy_on_write k r limit kind a n s = (
  let m = memory s; bs = blocks m in
  case RBT.lookup bs (host_block r) of None \<Rightarrow> (r,s) | Some b \<Rightarrow>
    if kind \<noteq> Store \<or> (case RBT.lookup bs k of None \<Rightarrow> False | Some _ \<Rightarrow> True) then (r,s) else
    (redirect r k (host_offset r) (region_len r) True,
     s\<lparr>memory := m\<lparr>blocks := RBT.insert k b bs\<rparr>\<rparr>))"

type_synonym view = "integer \<times> integer \<times> integer \<times> bool"

definition initial :: "SBPFV \<Rightarrow> bpf_bin \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow>
  integer list \<Rightarrow> view list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> (integer \<times> integer) list \<Rightarrow>
  integer \<Rightarrow> integer \<Rightarrow> integer list \<times> (vm_environment \<times> bpf_state) option" where
"initial v prog base fuel r0 r2 input views heap handler cost funcs gather frob = (
  let exe = raw_layout v (word64 base) prog;
      rs = init_reg_map(BR0 := word64 r0, BR1 := MM_INPUT_START, BR2 := word64 r2);
      fm = map_of (map (\<lambda>(k,p). (of_int (int_of_integer k), word64 p)) funcs);
      n = length input;
      bs = RBT.insert 3 (data_block (bytes input)) RBT.empty;
      backing = (if handler = 3 then RBT.insert 4 (data_block (replicate n 165)) bs else bs);
      inputs = map (\<lambda>(a,off,size,w). new_region (word64 a) 3 (number off) (number size) w) views;
      h = (if handler = 1 then resize_handler else if handler = 2 then writable_handler
           else if handler = 3 then redirect_handler 4 0 n
           else if handler = 4 then copy_on_write 4 else default_handler);
      env = \<lparr>executable = exe, function_registry = fm, syscalls = callbacks gather frob,
              on_violation = metered_handler (word64 cost) h\<rparr>
  in case create_memory_mapping default_config v exe (zero_block (number heap)) inputs backing of
       Err e \<Rightarrow> (error_detail e,None)
     | Ok m \<Rightarrow> ([],Some (env,init_bpf_state env rs m (word64 fuel))))"

definition snapshot :: "bpf_state \<Rightarrow> integer list" where
"snapshot st = (case st of BPF_OK s \<Rightarrow> map (\<lambda>x. uint64 x)
    (map (machine_regs s) [BR0, BR1, BR2, BR3, BR4, BR5, BR6, BR7, BR8, BR9, BR10] @ [machine_pc s])
  | _ \<Rightarrow> [])"

definition advance :: "vm_environment \<Rightarrow> bpf_state \<Rightarrow> bpf_state" where
"advance env st = (case st of BPF_OK s \<Rightarrow> fetch_step env s | _ \<Rightarrow> BPF_Err)"

definition execute :: "vm_environment \<Rightarrow> integer \<Rightarrow> bpf_state \<Rightarrow> bpf_state" where
"execute env fuel st = bpf_interp (Suc (number fuel)) env st"

definition outcome :: "bpf_state \<Rightarrow> (integer list \<times> runtime_state) option" where
"outcome st = (case st of BPF_Success r s \<Rightarrow> Some ([0,uint64 r],runtime s)
   | BPF_Error e s \<Rightarrow> Some (error_detail e,runtime s) | _ \<Rightarrow> None)"

definition counters :: "runtime_state \<Rightarrow> integer \<times> integer" where
"counters t = (uint64 (remaining_cu t),num (handler_calls t))"

definition inspect_block :: "runtime_state \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list" where
"inspect_block t k off n = (case RBT.lookup (blocks (memory t)) (number k) of
  None \<Rightarrow> [] | Some b \<Rightarrow> map (\<lambda>i. integer_of_int (uint (Option.the (block_mem b (of_nat i)))))
    [number off..<min (block_len b) (number off + number n)])"

definition inspect_views :: "runtime_state \<Rightarrow> (integer \<times> integer \<times> bool) list" where
"inspect_views t = map (\<lambda>(i,r). (uint64 (vm_addr r),num (region_len r),mutable_len r > 0))
  (filter (\<lambda>(i,r). vm_addr r \<ge> MM_INPUT_START \<and> region_len r > 0) (regions (memory t)))"

export_code version bytes accepted check_encoding initial snapshot advance execute outcome
  counters inspect_block inspect_views in OCaml module_name Model file_prefix model
end
