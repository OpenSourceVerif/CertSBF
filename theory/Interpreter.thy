section \<open> Interpreter of Solana rBPF \<close>

theory Interpreter
imports
  Main
  rBPFCommType rBPFSyntax vm_state vm Mem
  ebpf rBPFDecoder
begin

subsubsection  \<open> Interpreter State \<close>



definition eval_reg :: "dst_ty \<Rightarrow> reg_map \<Rightarrow> u64" where
"eval_reg dst rs = rs dst"

syntax "_upd_reg" :: "'a => 'b => 'c => 'a" ("_ # _ <-- _" [1000, 1000, 1000] 1)

(* Define the translation for the notation *)
translations
  "_upd_reg a b c" => "a(b := c)"


definition init_stack_state :: "vm_config \<Rightarrow> stack_state" where
"init_stack_state cfg = \<lparr>call_depth = 0,
  call_frames = replicate (depth_limit cfg)
    \<lparr>caller_saved_registers = [], frame_pointer = 0, target_pc = 0\<rparr>\<rparr>"

definition init_reg_map :: "reg_map" where
"init_reg_map = (\<lambda>_. 0)"

definition initial_frame_pointer :: "vm_config \<Rightarrow> SBPFV \<Rightarrow> u64" where
"initial_frame_pointer cfg v = MM_STACK_START +
  of_nat (if manual_stack_frame_bump v then stack_size cfg else frame_size cfg)"

definition init_bpf_state :: "vm_environment \<Rightarrow> reg_map \<Rightarrow> memory_mapping \<Rightarrow> u64 \<Rightarrow> bpf_state" where
"init_bpf_state env rs m n = (
  let cfg = config m; fp = initial_frame_pointer cfg (mapping_version m)
  in BPF_OK \<lparr>machine_pc = entry_pc (executable env), machine_regs = rs(BR10 := fp),
             machine_stack = init_stack_state cfg, runtime = initial_runtime m n\<rparr>)"

datatype 'a option2 =
  NOK |
  OKS (the: 'a) |
  OKN  

fun eval_snd_op_i32 :: "snd_op \<Rightarrow> reg_map \<Rightarrow> i32" where
"eval_snd_op_i32 (SOImm i) _ = scast i" |
"eval_snd_op_i32 (SOReg r) rs = scast (rs r)"

fun eval_snd_op_u32 :: "snd_op \<Rightarrow> reg_map \<Rightarrow> u32" where
"eval_snd_op_u32 (SOImm i) _ = ucast i" |
"eval_snd_op_u32 (SOReg r) rs = ucast (rs r)"

fun eval_snd_op_i64 :: "snd_op \<Rightarrow> reg_map \<Rightarrow> i64" where
"eval_snd_op_i64 (SOImm i) _ = scast i" |
"eval_snd_op_i64 (SOReg r) rs = scast (rs r)"

fun eval_snd_op_u64 :: "snd_op \<Rightarrow> reg_map \<Rightarrow> u64" where
"eval_snd_op_u64 (SOImm i) _ = scast i" |
"eval_snd_op_u64 (SOReg r) rs = rs r"

subsection  \<open> ALU \<close>

definition eval_alu32_aux1 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_alu32_aux1 bop dst sop rs is_v2 = (
  let dv :: i32 = scast (eval_reg dst rs);
      sv = eval_snd_op_i32 sop rs;
      extend = (\<lambda>x::i32. if is_v2 then ucast x else scast x) in
  case bop of
  BPF_ADD \<Rightarrow> OKS (rs#dst <-- (extend (dv + sv))) |
  BPF_SUB \<Rightarrow> OKS (rs#dst <-- (extend
    (case sop of SOImm _ \<Rightarrow> if is_v2 then sv - dv else dv - sv | SOReg _ \<Rightarrow> dv - sv))) |
  BPF_MUL \<Rightarrow> OKS (rs#dst <-- (extend (dv * sv))) |
  _ \<Rightarrow> OKN
)"

definition eval_alu32_aux2 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_alu32_aux2 bop dst sop rs = (
  let dv :: u32 = ucast (eval_reg dst rs) in (
  let sv :: u32 = eval_snd_op_u32 sop rs in (
  case bop of
  BPF_DIV \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                       else OKS (rs#dst <-- (ucast (dv div sv))) |
  BPF_OR  \<Rightarrow> OKS (rs#dst <-- (ucast (or dv sv))) |
  BPF_AND \<Rightarrow> OKS (rs#dst <-- (ucast (and dv sv))) |
  BPF_MOD \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                       else OKS (rs#dst <-- (ucast (dv mod sv))) |
  BPF_XOR \<Rightarrow> OKS (rs#dst <-- (ucast (xor dv sv))) |
  BPF_MOV \<Rightarrow> OKS (rs#dst <-- (ucast sv)) |
  BPF_LSH \<Rightarrow> OKS (rs#dst <-- (ucast (dv << unat (and sv 31)))) |
  BPF_RSH \<Rightarrow> OKS (rs#dst <-- (ucast (dv >> unat (and sv 31)))) |
  _ \<Rightarrow> OKN
)))"

definition eval_alu32_aux3 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_alu32_aux3 bop dst sop rs  = (
  let dv :: i32 = scast (eval_reg dst rs) in (
  let sv :: u32 = and (eval_snd_op_u32 sop rs) 31 in (
  case bop of
  BPF_ARSH \<Rightarrow> OKS (rs#dst <-- (and (ucast (arsh32 dv (unat sv))::u64) (ucast u32_MAX)) ) | 
  _ \<Rightarrow> OKN
)))"

definition eval_alu32 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_alu32 bop dst sop rs is_v2 = (
  case bop of
  BPF_ADD   \<Rightarrow> eval_alu32_aux1 bop dst sop rs is_v2 |
  BPF_SUB   \<Rightarrow> eval_alu32_aux1 bop dst sop rs is_v2 |
  BPF_MUL   \<Rightarrow> if \<not> is_v2 then eval_alu32_aux1 bop dst sop rs is_v2 else OKN  |
  BPF_DIV   \<Rightarrow> if \<not> is_v2 then eval_alu32_aux2 bop dst sop rs else OKN  |
  BPF_OR    \<Rightarrow> eval_alu32_aux2 bop dst sop rs  |
  BPF_AND   \<Rightarrow> eval_alu32_aux2 bop dst sop rs  |
  BPF_MOD   \<Rightarrow> if \<not> is_v2 then eval_alu32_aux2 bop dst sop rs else OKN  |
  BPF_XOR   \<Rightarrow> eval_alu32_aux2 bop dst sop rs  |
  BPF_MOV   \<Rightarrow> (case sop of
    SOReg src \<Rightarrow> if is_v2 then OKS (rs#dst <-- (scast (scast (rs src)::i32)))
                 else eval_alu32_aux2 bop dst sop rs |
    SOImm _ \<Rightarrow> eval_alu32_aux2 bop dst sop rs) |
  BPF_LSH   \<Rightarrow> eval_alu32_aux2 bop dst sop rs  |
  BPF_RSH   \<Rightarrow> eval_alu32_aux2 bop dst sop rs  |
  BPF_ARSH  \<Rightarrow> eval_alu32_aux3 bop dst sop rs 
)"

definition eval_alu64_aux1 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_alu64_aux1 bop dst sop rs is_v2 = (
  let dv :: u64 = eval_reg dst rs in (
  let sv :: u64 = eval_snd_op_u64 sop rs in (
  case bop of
  BPF_ADD \<Rightarrow> OKS (rs#dst <-- (dv+sv)) |
  BPF_SUB \<Rightarrow> (case sop of (SOReg i) \<Rightarrow> OKS (rs#dst <-- (dv - sv)) |
                           _ \<Rightarrow> (if \<not> is_v2 then OKS (rs#dst <-- (dv - sv))
                                else OKS (rs#dst <-- (sv - dv)))) |
  BPF_MUL \<Rightarrow> OKS (rs#dst <-- (dv * sv)) |
  BPF_DIV \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                       else OKS (rs#dst <-- (dv div sv)) |
  BPF_OR  \<Rightarrow> OKS (rs#dst <-- (or dv sv)) |
  BPF_AND \<Rightarrow> OKS (rs#dst <-- (and dv sv)) |
  BPF_MOD \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                       else OKS (rs#dst <-- (dv mod sv)) |
  BPF_XOR \<Rightarrow> OKS (rs#dst <-- (xor dv sv)) |
  BPF_MOV \<Rightarrow> OKS (rs#dst <-- sv) |
  _ \<Rightarrow> OKN
)))"


definition eval_alu64_aux2 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_alu64_aux2 bop dst sop rs = (
  let dv :: u64 = eval_reg dst rs in (
  let sv :: u32 = and (eval_snd_op_u32 sop rs) 63 in (
  case bop of
  BPF_LSH \<Rightarrow> OKS (rs#dst <-- (dv << unat sv)) |  \<comment> \<open> to unat \<close>
  BPF_RSH \<Rightarrow> OKS (rs#dst <-- (dv >> unat sv)) |  \<comment> \<open> to unat \<close>
  _ \<Rightarrow> OKN
)))" 

definition eval_alu64_aux3 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_alu64_aux3 bop dst sop rs = (
  let dv :: i64 = scast (eval_reg dst rs) in (
  let sv :: u32 = and (eval_snd_op_u32 sop rs) 63 in (
  case bop of
  BPF_ARSH \<Rightarrow> OKS (rs#dst <-- (ucast (arsh64 dv (unat sv))::u64)) |
  _ \<Rightarrow> OKN
)))"

definition eval_alu64 :: "binop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_alu64 bop dst sop rs is_v2 = (
  case bop of
  BPF_ADD   \<Rightarrow> eval_alu64_aux1 bop dst sop rs is_v2 |
  BPF_SUB   \<Rightarrow> eval_alu64_aux1 bop dst sop rs is_v2 |
  BPF_MUL   \<Rightarrow> if \<not> is_v2 then eval_alu64_aux1 bop dst sop rs is_v2 else OKN |
  BPF_DIV   \<Rightarrow> if \<not> is_v2 then eval_alu64_aux1 bop dst sop rs is_v2 else OKN |
  BPF_OR    \<Rightarrow> eval_alu64_aux1 bop dst sop rs is_v2 |
  BPF_AND   \<Rightarrow> eval_alu64_aux1 bop dst sop rs is_v2 |
  BPF_MOD   \<Rightarrow> if \<not> is_v2 then eval_alu64_aux1 bop dst sop rs is_v2 else OKN |
  BPF_XOR   \<Rightarrow> eval_alu64_aux1 bop dst sop rs is_v2 |
  BPF_MOV   \<Rightarrow> eval_alu64_aux1 bop dst sop rs is_v2 |
  BPF_LSH   \<Rightarrow> eval_alu64_aux2 bop dst sop rs |
  BPF_RSH   \<Rightarrow> eval_alu64_aux2 bop dst sop rs |
  BPF_ARSH  \<Rightarrow> eval_alu64_aux3 bop dst sop rs
)"

definition eval_neg32 :: "dst_ty \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_neg32 dst rs is_v2 = (if \<not> is_v2 then (let dv::i32 = scast (eval_reg dst rs) in
    OKS ( rs#dst <-- (and (ucast(-dv)::u64) (ucast u32_MAX))) )
  else OKN
)"

definition eval_neg64 :: "dst_ty \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_neg64 dst rs is_v2 = (if \<not> is_v2 then (let dv::i64 = scast (eval_reg dst rs) in
    OKS ( rs#dst <-- (ucast(-dv)::u64)) )
  else OKN
)"

definition eval_le :: "dst_ty \<Rightarrow> imm_ty \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_le dst imm rs is_v2 = (
  if \<not> is_v2 then (
    let dv = eval_reg dst rs in ((
      if imm = 16 then
        case (u16_of_u8_list (u8_list_of_u16 (ucast dv))) of
        None \<Rightarrow> OKN |
        Some v \<Rightarrow> OKS (rs#dst <-- (ucast v))
      else if imm = 32 then
        case u32_of_u8_list (u8_list_of_u32 (ucast dv)) of
        None \<Rightarrow> OKN |
        Some v \<Rightarrow> OKS (rs#dst <-- (ucast v))
      else if imm = 64 then
        case u64_of_u8_list (u8_list_of_u64 dv) of
        None \<Rightarrow> OKN |
        Some v \<Rightarrow> OKS (rs#dst <-- v)
      else OKN )))
  else OKN
)"

definition eval_be :: "dst_ty \<Rightarrow> imm_ty \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_be dst imm rs = (
    let dv = eval_reg dst rs in ((
      if imm = 16 then
        case (u16_of_u8_list (rev (u8_list_of_u16 (ucast dv)))) of
        None \<Rightarrow> OKN |
        Some v \<Rightarrow> OKS (rs#dst <-- (ucast v))
      else if imm = 32 then
        case (u32_of_u8_list (rev (u8_list_of_u32 (ucast dv)))) of
        None \<Rightarrow> OKN |
        Some v \<Rightarrow> OKS (rs#dst <-- (ucast v))
      else if imm = 64 then
        case u64_of_u8_list (rev (u8_list_of_u64 (ucast dv))) of
        None \<Rightarrow> OKN |
        Some v \<Rightarrow> OKS (rs#dst <-- v)
      else OKN))
)"

definition eval_hor64 :: "dst_ty \<Rightarrow> imm_ty \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_hor64 dst imm rs is_v2 = (
  if \<not> is_v2 then OKN
  else (
    let dv::u64 = eval_reg dst rs; dv2 = or dv (((ucast imm)::u64) << 32) in 
      OKS (rs#dst <-- dv2))
)"

subsection  \<open> PQR \<close>

(* Rust signed division truncates toward zero. *)
definition signed_quotient :: "int \<Rightarrow> int \<Rightarrow> int" where
"signed_quotient a b = sgn a * sgn b * (abs a div abs b)"

definition eval_pqr32_aux1 :: "pqrop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_pqr32_aux1 pop dst sop rs  = (
  let dv :: i32 = scast (eval_reg dst rs) in (
  let sv :: i32 = eval_snd_op_i32 sop rs in (
  let overflow = (dv = 0x80000000 \<and> sv = -1) in
  case pop of
  BPF_LMUL \<Rightarrow> OKS (rs#dst <-- (ucast (dv * sv))) |
  BPF_SDIV \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else if overflow then OKN
                        else OKS (rs#dst <-- (ucast (of_int (signed_quotient (sint dv) (sint sv)) :: i32))) |
  BPF_SREM \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else if overflow then OKN
                        else OKS (rs#dst <-- (ucast (of_int (sgn (sint dv) * (abs (sint dv) mod abs (sint sv))) :: i32))) |
  _ \<Rightarrow> OKN
)))"

definition eval_pqr32_aux2 :: "pqrop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_pqr32_aux2 pop dst sop rs = (
  let dv :: u32 = ucast (eval_reg dst rs) in (
  let sv :: u32 = eval_snd_op_u32 sop rs in (
  case pop of
  BPF_UDIV \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else OKS (rs#dst <-- (ucast (dv div sv))) |
  BPF_UREM \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else OKS (rs#dst <-- (ucast (dv mod sv))) |
  _ \<Rightarrow> OKN
)))"

definition eval_pqr32 :: "pqrop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_pqr32 pop dst sop rs is_v2 = (
  if \<not> is_v2 then OKN else(
  case pop of
  BPF_LMUL \<Rightarrow> eval_pqr32_aux1 pop dst sop rs  |
  BPF_UDIV \<Rightarrow> eval_pqr32_aux2 pop dst sop rs  | 
  BPF_UREM \<Rightarrow> eval_pqr32_aux2 pop dst sop rs  | 
  BPF_SDIV \<Rightarrow> eval_pqr32_aux1 pop dst sop rs  |
  BPF_SREM \<Rightarrow> eval_pqr32_aux1 pop dst sop rs 
))"

definition eval_pqr64_aux1 :: "pqrop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_pqr64_aux1 pop dst sop rs  = (
  let dv :: u64 = eval_reg dst rs in (
  let sv :: u64 = (case sop of SOImm i \<Rightarrow> ucast i | SOReg r \<Rightarrow> rs r) in (
  case pop of
  BPF_LMUL \<Rightarrow> OKS (rs#dst <-- (dv * eval_snd_op_u64 sop rs)) |
  BPF_UDIV \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else OKS (rs#dst <-- (ucast (dv div sv))) | 
  BPF_UREM \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else OKS (rs#dst <-- (ucast (dv mod sv)))  |
  _ \<Rightarrow> OKN   
)))"

definition eval_pqr64_aux2 :: "pqrop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> reg_map option2" where
"eval_pqr64_aux2 pop dst sop rs = (
  let dv :: i64 = scast (eval_reg dst rs) in (
  let sv :: i64 = eval_snd_op_i64 sop rs in (
  let overflow = (dv = 0x8000000000000000 \<and> sv = -1) in
  case pop of
  BPF_SDIV \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else if overflow then OKN
                        else OKS (rs#dst <-- (ucast (of_int (signed_quotient (sint dv) (sint sv)) :: i64))) |
  BPF_SREM \<Rightarrow> if sv = 0 then (case sop of SOImm _ \<Rightarrow> NOK | _ \<Rightarrow> OKN)
                        else if overflow then OKN
                        else OKS (rs#dst <-- (ucast (of_int (sgn (sint dv) * (abs (sint dv) mod abs (sint sv))) :: i64))) |
  _ \<Rightarrow> OKN  
)))"

definition eval_pqr64 :: "pqrop \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_pqr64 pop dst sop rs is_v2 = (
  if \<not> is_v2 then OKN else(
  case pop of
  BPF_LMUL \<Rightarrow> eval_pqr64_aux1 pop dst sop rs |  
  BPF_UDIV \<Rightarrow> eval_pqr64_aux1 pop dst sop rs | 
  BPF_UREM \<Rightarrow> eval_pqr64_aux1 pop dst sop rs | 
  BPF_SDIV \<Rightarrow> eval_pqr64_aux2 pop dst sop rs | 
  BPF_SREM \<Rightarrow> eval_pqr64_aux2 pop dst sop rs
))"

definition eval_pqr64_2 :: "pqrop2 \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow> reg_map \<Rightarrow> bool \<Rightarrow> reg_map option2" where
"eval_pqr64_2 pop2 dst sop rs is_v2 = (
  if \<not> is_v2 then OKN else(
  let dv = eval_reg dst rs;
      product = (case pop2 of
        BPF_UHMUL \<Rightarrow> uint dv * (case sop of SOImm i \<Rightarrow> uint i | SOReg r \<Rightarrow> uint (rs r)) |
        BPF_SHMUL \<Rightarrow> sint dv * sint (eval_snd_op_i64 sop rs))
  in OKS (rs#dst <-- (of_int (drop_bit 64 product)))
))"

subsection  \<open> MEM \<close>

definition eval_store :: "access_violation_handler \<Rightarrow> memory_chunk \<Rightarrow> dst_ty \<Rightarrow> snd_op \<Rightarrow>
    off_ty \<Rightarrow> reg_map \<Rightarrow> runtime_state \<Rightarrow> unit access_result" where
"eval_store h chk dst sop off rs t =
  MemoryAccess.store (Some h) chk (rs dst + scast off)
    (memory_chunk_value_of_u64 chk (eval_snd_op_u64 sop rs)) t"

definition eval_load :: "access_violation_handler \<Rightarrow> memory_chunk \<Rightarrow> dst_ty \<Rightarrow> src_ty \<Rightarrow>
    off_ty \<Rightarrow> reg_map \<Rightarrow> runtime_state \<Rightarrow> reg_map access_result" where
"eval_load h chk dst src off rs t = (
  let (result,t') = MemoryAccess.load (Some h) chk (rs src + scast off) t
  in case result of Err e \<Rightarrow> (Err e,t') | Ok v \<Rightarrow>
    (case v of Vundef \<Rightarrow> (Err InvalidInstruction,t')
     | Vlong x \<Rightarrow> (Ok (rs(dst := x)),t')
     | Vint x \<Rightarrow> (Ok (rs(dst := ucast x)),t')
     | Vshort x \<Rightarrow> (Ok (rs(dst := ucast x)),t')
     | Vbyte x \<Rightarrow> (Ok (rs(dst := ucast x)),t')))"

definition eval_load_imm :: "dst_ty \<Rightarrow> imm_ty \<Rightarrow> imm_ty \<Rightarrow> reg_map \<Rightarrow> reg_map" where
"eval_load_imm dst imm1 imm2 rs = (
  let v :: u64 = or (and (ucast imm1) 0xffffffff) ((ucast imm2) << 32) in
    (rs#dst <-- v)
)"


subsection  \<open> JUMP \<close>

definition eval_jmp :: "condition \<Rightarrow> 'a::len word \<Rightarrow> 'a word \<Rightarrow> bool" where
"eval_jmp cond x y = (case cond of
  Eq  \<Rightarrow> x = y |
  Gt  \<Rightarrow> x > y |
  Ge  \<Rightarrow> x \<ge> y |
  Lt  \<Rightarrow> x < y |
  Le  \<Rightarrow> x \<le> y |
  SEt \<Rightarrow> and x y \<noteq> 0 |
  Ne  \<Rightarrow> x \<noteq> y |
  SGt \<Rightarrow> y <s x |
  SGe \<Rightarrow> y \<le>s x |
  SLt \<Rightarrow> x <s y |
  SLe \<Rightarrow> x \<le>s y
)"

subsection  \<open> CALL \<close>

definition push_frame :: "vm_config \<Rightarrow> reg_map \<Rightarrow> stack_state \<Rightarrow> SBPFV \<Rightarrow> u64 \<Rightarrow>
    (reg_map \<times> stack_state) option" where
"push_frame cfg rs ss v pc = (
  let fp = rs BR10;
      frame = \<lparr>caller_saved_registers = [rs BR6, rs BR7, rs BR8, rs BR9],
               frame_pointer = fp, target_pc = pc + 1\<rparr>;
      depth = call_depth ss in
  if Suc (unat depth) \<ge> depth_limit cfg then None else
    Some ((if manual_stack_frame_bump v then rs else (rs#BR10 <-- (fp + of_nat (frame_size cfg)))),
          ss\<lparr>call_depth := depth + 1,
             call_frames := (call_frames ss)[unat depth := frame]\<rparr>)
)"

(* CALLX uses the immediate register index in V0/V1. The decoder selects
   the src field in V2 and the dst field in V3/V4. *)
definition eval_call_reg :: "bpf_ireg \<Rightarrow> imm_ty \<Rightarrow> reg_map \<Rightarrow> SBPFV \<Rightarrow> u64 \<Rightarrow> u64 option" where
"eval_call_reg reg imm rs v program_vm_addr = (
  let target = (if v = V2 \<or> callx_uses_dst_reg v then Some reg
                else if imm < 10 then u4_to_bpf_ireg (ucast imm) else None) in
  case target of None \<Rightarrow> None | Some r \<Rightarrow>
    if r = BR10 \<or> rs r < program_vm_addr then None
    else Some ((rs r - program_vm_addr) div of_nat INSN_SIZE)
)"



definition eval_call_imm :: "u64 \<Rightarrow> src_ty \<Rightarrow> imm_ty \<Rightarrow> SBPFV \<Rightarrow> func_map \<Rightarrow> u64 option" where
"eval_call_imm pc src imm v fm = (
  if static_syscalls v then
    (if src = BR1 then Some (pc + 1 + scast imm) else None)
  else get_function_registry (ucast imm) fm
)"

definition pop_frame:: "stack_state \<Rightarrow> CallFrame" where 
"pop_frame ss = (call_frames ss)!(unat (call_depth ss - 1)) "

subsection  \<open> EXIT \<close>
                                       
definition eval_exit :: "reg_map \<Rightarrow> stack_state \<Rightarrow> (u64 \<times> reg_map \<times> stack_state)" where
"eval_exit rs ss = (
  let x = call_depth ss-1 in
  let frame = pop_frame ss in
  let rs'= (((((
            rs#BR10 <-- (frame_pointer frame))
              #BR9  <-- ((caller_saved_registers frame)!(3)))
              #BR8  <-- ((caller_saved_registers frame)!(2)))
              #BR7  <-- ((caller_saved_registers frame)!(1)))
              #BR6  <-- ((caller_saved_registers frame)!(0))) in 
  let ss' = ss\<lparr>call_depth := x\<rparr> in
  let pc = target_pc frame in 
    (pc, rs', ss')
)"

subsection  \<open> step \<close>

definition fail :: "ebpf_error \<Rightarrow> machine_state \<Rightarrow> bpf_state" where
"fail e s = BPF_Error e (s\<lparr>runtime := settle (runtime s)\<rparr>)"

definition next_state :: "machine_state \<Rightarrow> u64 \<Rightarrow> reg_map \<Rightarrow> bpf_state" where
"next_state s pc rs = BPF_OK (s\<lparr>machine_pc := pc, machine_regs := rs\<rparr>)"

definition enter_function :: "vm_environment \<Rightarrow> machine_state \<Rightarrow> u64 \<Rightarrow> bpf_state" where
"enter_function env s npc = (
  let m = memory (runtime s)
  in if (unat npc + 1) * INSN_SIZE > length (text_section (executable env))
     then fail CallOutsideTextSegment s
     else case push_frame (config m) (machine_regs s) (machine_stack s) (mapping_version m) (machine_pc s) of
       None \<Rightarrow> fail CallDepthExceeded s
     | Some (rs,ss) \<Rightarrow> BPF_OK (s\<lparr>machine_pc := npc, machine_regs := rs, machine_stack := ss\<rparr>))"

definition call_imm :: "vm_environment \<Rightarrow> machine_state \<Rightarrow> src_ty \<Rightarrow> imm_ty \<Rightarrow> bpf_state" where
"call_imm env s src imm = (
  let v = mapping_version (memory (runtime s)); pc = machine_pc s; rs = machine_regs s;
      callback = (if static_syscalls v \<and> src \<noteq> BR0 then None else syscalls env (ucast imm));
      target = (case eval_call_imm pc src imm v (function_registry env) of
        Some p \<Rightarrow> if static_syscalls v \<and> (unat p + 1) * INSN_SIZE > length (text_section (executable env))
                  then None else Some p | None \<Rightarrow> None)
  in case callback of
     None \<Rightarrow> (case target of None \<Rightarrow> fail UnsupportedInstruction s
             | Some npc \<Rightarrow> enter_function env s npc)
   | Some f \<Rightarrow> (let (res,t) = f (on_violation env) rs (settle (runtime s));
                    s' = s\<lparr>runtime := resume_meter t\<rparr>
               in case res of Err e \<Rightarrow> fail e s' | Ok ret \<Rightarrow>
                 (let regs = rs(BR0 := ret)
                  in case target of None \<Rightarrow> next_state s' (pc+1) regs
                   | Some npc \<Rightarrow> enter_function env (s'\<lparr>machine_regs := regs\<rparr>) npc)))"

definition finish_alu :: "machine_state \<Rightarrow> ebpf_error \<Rightarrow> reg_map option2 \<Rightarrow> bpf_state" where
"finish_alu s e r = (case r of NOK \<Rightarrow> BPF_Err | OKN \<Rightarrow> fail e s
  | OKS rs \<Rightarrow> next_state s (machine_pc s + 1) rs)"

definition step :: "vm_environment \<Rightarrow> machine_state \<Rightarrow> bpf_instruction \<Rightarrow> bpf_state" where
"step env st ins = (
  let t = runtime st; pc = machine_pc st; rs = machine_regs st; ss = machine_stack st;
      sv = mapping_version (memory t); is_v2 = (sv = V2);
      t' = t\<lparr>pending_cu := pending_cu t + 1\<rparr>; s = st\<lparr>runtime := t'\<rparr>;
      h = on_violation env; alu = finish_alu s; next = next_state s (pc + 1)
  in if pending_cu t \<ge> meter_limit t then fail ExceededMaxInstructions st else
  case ins of
  BPF_ALU bop d sop \<Rightarrow> alu DivideByZero (eval_alu32 bop d sop rs is_v2) |
  BPF_ALU64 bop d sop \<Rightarrow> alu DivideByZero (eval_alu64 bop d sop rs is_v2) |
  BPF_ADD_STK i \<Rightarrow> (if manual_stack_frame_bump sv then next (rs(BR10 := rs BR10 + scast i))
                    else fail UnsupportedInstruction s) |
  BPF_LE d i \<Rightarrow> alu InvalidInstruction (eval_le d i rs is_v2) |
  BPF_BE d i \<Rightarrow> alu InvalidInstruction (eval_be d i rs) |
  BPF_NEG32_REG d \<Rightarrow> alu UnsupportedInstruction (eval_neg32 d rs is_v2) |
  BPF_NEG64_REG d \<Rightarrow> alu UnsupportedInstruction (eval_neg64 d rs is_v2) |
  BPF_LDX chk d src off \<Rightarrow> (case eval_load h chk d src off rs t' of
      (Err e,u) \<Rightarrow> fail e (s\<lparr>runtime := u\<rparr>)
    | (Ok regs,u) \<Rightarrow> next_state (s\<lparr>runtime := u\<rparr>) (pc+1) regs) |
  BPF_ST chk d sop off \<Rightarrow> (case eval_store h chk d sop off rs t' of
      (Err e,u) \<Rightarrow> fail e (s\<lparr>runtime := u\<rparr>)
    | (Ok _,u) \<Rightarrow> next_state (s\<lparr>runtime := u\<rparr>) (pc+1) rs) |
  BPF_LD_IMM d lo hi \<Rightarrow> (if is_v2 then fail UnsupportedInstruction s
                          else next_state s (pc+2) (eval_load_imm d lo hi rs)) |
  BPF_PQR pop d sop \<Rightarrow> alu (if eval_snd_op_u32 sop rs = 0 then DivideByZero else DivideOverflow)
                         (eval_pqr32 pop d sop rs is_v2) |
  BPF_PQR64 pop d sop \<Rightarrow> alu (if eval_snd_op_u64 sop rs = 0 then DivideByZero else DivideOverflow)
                           (eval_pqr64 pop d sop rs is_v2) |
  BPF_PQR2 pop d sop \<Rightarrow> alu UnsupportedInstruction (eval_pqr64_2 pop d sop rs is_v2) |
  BPF_HOR64_IMM d i \<Rightarrow> alu UnsupportedInstruction (eval_hor64 d i rs is_v2) |
  BPF_JA off \<Rightarrow> next_state s (pc + scast off + 1) rs |
  BPF_JUMP cond dst sop off \<Rightarrow>
    next_state s (pc + 1 + (if eval_jmp cond (rs dst) (eval_snd_op_u64 sop rs)
                              then scast off else 0)) rs |
  BPF_JUMP32 cond dst sop off \<Rightarrow>
    (if enable_jmp32 sv then
       next_state s (pc + 1 + (if eval_jmp cond (ucast (rs dst)) (eval_snd_op_u32 sop rs)
                                then scast off else 0)) rs
     else fail UnsupportedInstruction s) |
  BPF_CALL_IMM src imm \<Rightarrow> call_imm env s src imm |
  BPF_CALL_REG reg imm \<Rightarrow> (
    case eval_call_reg reg imm rs sv (text_section_vaddr (executable env)) of
      None \<Rightarrow> fail CallOutsideTextSegment s
    | Some npc \<Rightarrow> enter_function env s npc) |
  BPF_EXIT \<Rightarrow> (if call_depth ss = 0 then BPF_Success (rs BR0) (s\<lparr>runtime := settle t'\<rparr>)
    else (let (pc',rs',ss') = eval_exit rs ss
          in next_state (s\<lparr>machine_stack := ss'\<rparr>) pc' rs'))
)"

definition fetch_step :: "vm_environment \<Rightarrow> machine_state \<Rightarrow> bpf_state" where
"fetch_step env s = (
  let t = runtime s; v = mapping_version (memory t); prog = text_section (executable env);
      pc = unat (machine_pc s)
  in if pending_cu t \<ge> meter_limit t then fail ExceededMaxInstructions s
     else case bpf_find_instr v pc prog of
       Some i \<Rightarrow> step env s i
     | None \<Rightarrow> fail (if pc * INSN_SIZE \<ge> length prog then ExecutionOverrun else UnsupportedInstruction)
                    (s\<lparr>runtime := t\<lparr>pending_cu := pending_cu t + 1\<rparr>\<rparr>))"

fun bpf_interp :: "nat \<Rightarrow> vm_environment \<Rightarrow> bpf_state \<Rightarrow> bpf_state" where
"bpf_interp 0 env st = (case st of BPF_OK s \<Rightarrow> fail ExceededMaxInstructions s | _ \<Rightarrow> st)" |
"bpf_interp (Suc n) env st = (case st of
   BPF_OK s \<Rightarrow> bpf_interp n env (fetch_step env s) | _ \<Rightarrow> st)"

definition int_to_u8_list :: "int list \<Rightarrow> u8 list" where
"int_to_u8_list lp = (map (\<lambda>i. of_int i) lp)"




definition intlist_to_reg_map :: "int list \<Rightarrow> reg_map" where
" intlist_to_reg_map l = ( \<lambda> r.
    case r of BR0 \<Rightarrow> of_int (l!0) |
              BR1 \<Rightarrow> of_int (l!1) |
              BR2 \<Rightarrow> of_int (l!2) |
              BR3 \<Rightarrow> of_int (l!3) |
              BR4 \<Rightarrow> of_int (l!4) |
              BR5 \<Rightarrow> of_int (l!5) |
              BR6 \<Rightarrow> of_int (l!6) |
              BR7 \<Rightarrow> of_int (l!7) |
              BR8 \<Rightarrow> of_int (l!8) |
              BR9 \<Rightarrow> of_int (l!9) |
              BR10\<Rightarrow> of_int (l!10)
)"

definition sbpf_version :: "int \<Rightarrow> SBPFV option" where
"sbpf_version n = (if n = 0 then Some V0 else if n = 1 then Some V1
  else if n = 2 then Some V2 else if n = 3 then Some V3 else if n = 4 then Some V4 else None)"

definition test_start :: "SBPFV \<Rightarrow> bpf_bin \<Rightarrow> reg_map \<Rightarrow> u8 list \<Rightarrow> u64 \<Rightarrow>
    (vm_environment \<times> bpf_state) option" where
"test_start v prog rs input budget = (
  let exe = raw_layout v MM_BYTECODE_START prog;
      env = \<lparr>executable = exe, function_registry = Map.empty, syscalls = Map.empty,
             on_violation = default_handler\<rparr>;
      bs = RBT.insert 3 (data_block input) RBT.empty
  in case create_memory_mapping default_config v exe (zero_block 0)
            [new_region MM_INPUT_START 3 0 (length input) True] bs of
       Err _ \<Rightarrow> None | Ok m \<Rightarrow> Some (env,init_bpf_state env rs m budget))"

definition bpf_interp_test ::
  "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool \<Rightarrow> bool" where
"bpf_interp_test lp lm lc v fuel res is_ok = (
  case sbpf_version v of None \<Rightarrow> False | Some sv \<Rightarrow>
  (case test_start sv (int_to_u8_list lp) (init_reg_map(BR1 := MM_INPUT_START))
          (int_to_u8_list lm) (of_int fuel) of None \<Rightarrow> False
   | Some (env,st) \<Rightarrow> (case bpf_interp (nat fuel) env st of
       BPF_Success x _ \<Rightarrow> is_ok \<and> x = of_int res | BPF_Error _ _ \<Rightarrow> \<not> is_ok | _ \<Rightarrow> False)))"

definition int_to_bpf_ireg :: "int \<Rightarrow> bpf_ireg" where
"int_to_bpf_ireg i = (
  case u4_to_bpf_ireg (of_int i) of
  None \<Rightarrow> BR0 |
  Some v \<Rightarrow> v
)"

definition step_test ::
  "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
"step_test lp lr lm lc v fuel ipc i res = (
  case sbpf_version v of None \<Rightarrow> False | Some sv \<Rightarrow>
   (case test_start sv (int_to_u8_list lp) (intlist_to_reg_map lr)
           (int_to_u8_list lm) (of_int fuel) of
      Some (env,BPF_OK s) \<Rightarrow> (case fetch_step env s of BPF_OK s' \<Rightarrow>
        (case (if length lp = 16 \<and> hd lp \<noteq> 0x18 then fetch_step env s' else BPF_OK s') of
           BPF_OK t \<Rightarrow> machine_pc t = of_int ipc \<and> machine_regs t (int_to_bpf_ireg i) = of_int res
         | _ \<Rightarrow> False)
        | _ \<Rightarrow> False)
    | _ \<Rightarrow> False))"

(*
definition step_test1 ::
  "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (u64 * u64) option" where
"step_test1 lp lr lm lc v fuel ipc i = (
  let prog  = int_to_u8_list lp in
  let rs    = ((intlist_to_reg_map lr)#BR10 <--
      (MM_STACK_START + (stack_frame_size * max_call_depth))) in
  let m     = u8_list_to_mem (int_to_u8_list lm) in
  let stk   = init_stack_state in
  let sv    = if v = 1 then V1 else V2 in
  let fm    = init_func_map in (
    case bpf_find_instr 0 prog of
    None \<Rightarrow> None |
    Some ins0 \<Rightarrow> 
      let st1 = step 0 ins0 rs m stk sv fm True 0x100000000 0 3 in
        if prog!(0) = 0x18 \<or> length lp = 8 then ( \<comment> \<open> for ALU,branch, memory load \<close>
          case st1 of
          BPF_OK pc1 rs1 _ _ _ _ _ _ \<Rightarrow> Some (pc1, rs1 (int_to_bpf_ireg i)) |
          _ \<Rightarrow> None )
        else if length lp = 16 then ( \<comment> \<open> for memory store \<close>
          case st1 of
          BPF_OK pc1 rs1 m1 ss1 sv1 fm1 cur_cu1 remain_cu1 \<Rightarrow> (
            case bpf_find_instr 1 prog of
            None \<Rightarrow> None |
            Some ins1 \<Rightarrow> (
              case step pc1 ins1 rs1 m1 ss1 sv1 fm1 True 0x100000000 1 2 of
              BPF_OK pc2 rs2 _ _ _ _ _ _ \<Rightarrow> Some (pc2, rs2 (int_to_bpf_ireg i)) |
              _ \<Rightarrow> None ) ) |
          _ \<Rightarrow> None )
        else None )
)"
value "step_test1
  [ 0x18, 0x00, 0x00, 0x00, 0x12, 0x34, 0x56, 0x78,
    0x00, 0x00, 0x00, 0x00, 0x9a, 0xbc, 0xde, 0xf0]
  [ 0x0000000000000000, 0xB93C732C3C25264D, 0x7BED36F9786AA8FF, 0x23A0682F7E883EB9,
    0x343330A3A66902F7, 0x0D74ED1EBAD8DF8E, 0x5012F6BEC353AAC1, 0x4509C87940AB1BDE,
    0x9C443012D4B72741, 0xB5D25DFEA9184088]
  []
  [] 2 2 2 0" *)

(*
value "step_test
  [ 0x63, 0x90, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x79, 0x08, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00]
  [ 0x0000000000000000, 0xB93C732C3C25264D, 0x7BED36F9786AA8FF, 0x23A0682F7E883EB9,
    0x343330A3A66902F7, 0x0D74ED1EBAD8DF8E, 0x5012F6BEC353AAC1, 0x4509C87940AB1BDE,
    0x9C443012D4B72741, 0xB5D25DFEA9184088]
  [ 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A,
    0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15,
    0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B, 0x1C, 0x1D, 0x1E, 0x1F, 0x20,
    0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B,
    0x2C, 0x2D, 0x2E, 0x2F, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36,
    0x37, 0x38, 0x39, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E, 0x3F, 0x40, 0x41,
    0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C,
    0x4D, 0x4E, 0x4F, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57,
    0x58, 0x59, 0x5A, 0x5B, 0x5C, 0x5D, 0x5E, 0x5F, 0x60, 0x61, 0x62,
    0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6A, 0x6B, 0x6C, 0x6D]
  [] 2 2 2 8 0x3B3A3938A9184088"

*)

(*
value "(of_int (-8613303245920329199::int)::u64)"

value "bpf_interp_test
  [191, 16, 0, 0, 0, 0, 0, 0, 106, 0, 0, 0, 52, 18, 0, 0, 105, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0]
  [0xff, 0xff]
  []
  2 4 0x1234" *)
(*
value "let l :: u32 list = [1] in l[0 := 2]" *)

(*
value "bpf_interp_test
  [ 183, 0, 0, 0, 0, 0, 0, 0,
    183, 8, 0, 0, 1, 0, 0, 0,
    103, 8, 0, 0, 32, 0, 0, 0,
    71, 8, 0, 0, 48, 0, 0, 0,
    141, 128, 0, 0, 0, 0, 0, 0,
    149, 0, 0, 0, 0, 0, 0, 0,
    183, 0, 0, 0, 42, 0, 0, 0,
    149, 0, 0, 0, 0, 0, 0, 0]
  [] []
  2 8
  0x2a" *)

(*
value "bpf_interp_test
  [ 0xb7, 0x06, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00,
    0xb7, 0x07, 0x00, 0x00, 0x22, 0x00, 0x00, 0x00,
    0xb7, 0x08, 0x00, 0x00, 0x44, 0x00, 0x00, 0x00,
    0xb7, 0x09, 0x00, 0x00, 0x88, 0x00, 0x00, 0x00,
    0x85, 0x10, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00,
    0xbf, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0f, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0f, 0x90, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xb7, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xb7, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xb7, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xb7, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  [] []
  2 15
  0xff" *)

(*
value "(and (4::u32) 63)"
value "(2::u64) << (unat (and (4::u32) 63))"

value "bpf_interp_test
  [ 0xb4, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xb7, 0x01, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 
    0x75, 0x01, 0x05, 0x00, 0xff, 0xff, 0xff, 0xff, 
    0x75, 0x01, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 
    0xb4, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 
    0xb7, 0x01, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 
    0x75, 0x01, 0x01, 0x00, 0xff, 0xff, 0xff, 0xff, 
    0xb4, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09]
  []
  2 8 0x1"

value "loadv M8 (u8_list_to_mem (int_to_u8_list [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09])) 2" *)

(*
value "loadv M16 (u8_list_to_mem (int_to_u8_list [0x11, 0x22, 0x33])) 1"
(**r return 0x3322 = 13090 *)
value "(u16_of_u8_list (rev (u8_list_of_u16 (ucast (0x3322::u64)))))"
(**r return 0x2233 = 8755 *)
value "case storev M16 init_mem 0 (Vshort 0x1122) of None \<Rightarrow> None | Some m \<Rightarrow> loadv M16 m 0"
(**r return 0x1122 =4386 *)
*)


lemma "((ucast ((ucast (i::i32))::u64)) :: u32) = ((ucast (i::i32))::u32)"
proof-

   have n:"take_bit LENGTH(32)  (uint i) = take_bit 32 (uint i)" by auto
   have m:"take_bit LENGTH(64)  (uint i) = take_bit 64 (uint i)" by auto

  have "((ucast ((word_of_int (uint i))::u64)) :: u32)  = ((ucast ((word_of_int (uint i))::u32)) :: u32)"
    using n m 
    by (smt (verit, best) bintr_uint len_signed nat_le_linear numeral_Bit0_eq_double numeral_le_iff
         of_int_uint semiring_norm(69) take_bit_tightened_less_eq_int unsigned_ucast_eq)
   then show ?thesis by auto
qed

lemma "((ucast ((ucast (i::i32))::u64)) :: u32) = ((ucast (i::i32))::u32)"
proof-
  
  
  have "((ucast ((ucast (i::i32))::u64)) :: u32) = ((ucast ((word_of_int (uint i))::u64)) :: u32) " 
    by auto
  also have "((ucast ((word_of_int (uint i))::u64)) :: u32)  = ((ucast ((word_of_int (uint i))::u32)) :: u32)"
  proof- 
    have n:"take_bit LENGTH(32)  (uint i) = take_bit 32 (uint i)" by auto
    moreover  have m:"take_bit LENGTH(64)  (uint i) = take_bit 64 (uint i)" by auto
    have "of_nat (nat (take_bit 32 (uint i))) = ((ucast ((word_of_int (uint i))::u32)))"
      using unsigned_of_int n  by metis
    moreover have "of_nat (nat (take_bit 64 (uint i))) = ((ucast ((word_of_int (uint i))::u64)))"
      using unsigned_of_int m  by metis 
    
    moreover have "take_bit 32 (uint i) = take_bit 64 (uint i)"
      by (smt (verit) Suc_1 bintr_uint len_bit0 len_signed m mult_le_mono mult_numeral_left_semiring_numeral n not_less_eq_eq numeral_Bit0_eq_double numeral_le_one_iff numeral_times_numeral semiring_norm(69) verit_comp_simplify1(2))
 
    then have "of_nat (nat (take_bit 32 (uint i))) = of_nat (nat (take_bit 64 (uint i)))"
      by auto
    ultimately show ?thesis by metis
  qed
  finally show ?thesis by auto
qed


lemma "\<exists> x y. ((scast(x::u8))::i8) + ((scast(y::u8))::i8) = (scast(x+y)::i8)"
  by (metis (no_types, lifting) of_int_add scast_nop1)

lemma "\<forall> x y. ((scast(x::u8))::i8) + ((scast(y::u8))::i8) = (scast(x+y)::i8)"
  by (metis (mono_tags, opaque_lifting) of_int_add of_int_sint scast_id scast_nop2 scast_scast_id(2))

lemma "\<exists> x y. ((ucast(x::i8))::u8) + ((ucast(y::i8))::u8) = (ucast(x+y)::u8)"
  by (metis add_0 unsigned_0)


lemma cast_lemma3:"(x::u32) = (ucast(x::u32)::u32)"
  by simp

end