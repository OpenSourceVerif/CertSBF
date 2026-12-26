theory MemoryAccess
imports MemoryMapping
begin

record runtime_state =
  memory :: memory_mapping
  remaining_cu :: u64
  meter_limit :: u64
  pending_cu :: u64
  handler_calls :: nat

type_synonym 'a access_result = "('a, ebpf_error) Result \<times> runtime_state"
type_synonym access_violation_handler =
  "memory_region \<Rightarrow> nat \<Rightarrow> access_type \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow> runtime_state \<Rightarrow>
   memory_region \<times> runtime_state"

definition initial_runtime :: "memory_mapping \<Rightarrow> u64 \<Rightarrow> runtime_state" where
"initial_runtime m fuel = \<lparr>memory = m, remaining_cu = fuel, meter_limit = fuel,
  pending_cu = 0, handler_calls = 0\<rparr>"

definition consume :: "u64 \<Rightarrow> runtime_state \<Rightarrow> runtime_state" where
"consume n s = s\<lparr>remaining_cu := remaining_cu s - min n (remaining_cu s)\<rparr>"

definition settle :: "runtime_state \<Rightarrow> runtime_state" where
"settle s = (consume (pending_cu s) s)\<lparr>pending_cu := 0\<rparr>"

definition resume_meter :: "runtime_state \<Rightarrow> runtime_state" where
"resume_meter s = s\<lparr>meter_limit := remaining_cu s, pending_cu := 0\<rparr>"

definition generate_access_violation ::
  "memory_mapping \<Rightarrow> access_type \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow> ebpf_error" where
"generate_access_violation m kind a n = (
  let cfg = config m;
      d = max (-(2^63)) (sint a - sint MM_STACK_START);
      frame = (if frame_size cfg = 0 then 0 else sgn d * (abs d div int (frame_size cfg)));
      allocated = (case find_region m a of None \<Rightarrow> False | Some (i,r) \<Rightarrow>
        vm_addr r \<le> a \<and> unat a < region_end r);
      base = and a (- MM_BYTECODE_START);
      name = (if \<not> allocated then Unallocated else if base = MM_BYTECODE_START then Program
              else if base = MM_STACK_START then Stack else if base = MM_HEAP_START then Heap
              else if base = MM_INPUT_START then Input else Allocated)
  in if \<not> manual_stack_frame_bump (mapping_version m) \<and> -1 \<le> frame \<and> frame \<le> int (depth_limit cfg)
     then StackAccessViolation kind a n frame else AccessViolation kind a n name)"

definition default_handler :: access_violation_handler where
"default_handler r limit kind a n s = (r,s)"

text \<open>The candidate is a copy. Install it only if translation and replacement
  both succeed. Host effects, including charges, survive a failed retry.\<close>
definition map_second_attempt :: "access_violation_handler \<Rightarrow> access_type \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow>
  runtime_state \<Rightarrow> host_buffer access_result" where
"map_second_attempt h kind a n s = (
  let m = memory s; fail = (\<lambda>t. (Err (generate_access_violation (memory t) kind a n), t))
  in case find_region m a of None \<Rightarrow> fail s | Some (i,r) \<Rightarrow>
    (let (r',t) = h r (region_max_len m i r) kind a n (s\<lparr>handler_calls := Suc (handler_calls s)\<rparr>)
     in case vm_to_host_buffer r' kind a n of None \<Rightarrow> fail t | Some buf \<Rightarrow>
       (case replace_region (memory t) i r' of Err e \<Rightarrow> (Err e,t)
        | Ok m' \<Rightarrow> (Ok buf,t\<lparr>memory := m'\<rparr>))))"

definition translate :: "access_violation_handler option \<Rightarrow> access_type \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow>
  runtime_state \<Rightarrow> host_buffer access_result" where
"translate h kind a n s = (case map_memory (memory s) kind a n of
  Some buf \<Rightarrow> (Ok buf,s) | None \<Rightarrow> (case h of
    None \<Rightarrow> (Err (generate_access_violation (memory s) kind a n),s)
  | Some f \<Rightarrow> (let (x,t) = map_second_attempt f kind a n (settle s) in (x,resume_meter t))))"

definition load :: "access_violation_handler option \<Rightarrow> memory_chunk \<Rightarrow> u64 \<Rightarrow>
  runtime_state \<Rightarrow> val access_result" where
"load h chunk a s = (
  let (x,t) = translate h Load a (chunk_size chunk) s
  in case x of Err e \<Rightarrow> (Err e,t) | Ok buf \<Rightarrow>
    (case RBT.lookup (blocks (memory t)) (buffer_block buf) of
      None \<Rightarrow> (Err InvalidInstruction,t) | Some b \<Rightarrow>
        (case loadv chunk (block_mem b) (of_nat (buffer_offset buf)) of
          None \<Rightarrow> (Err InvalidInstruction,t) | Some v \<Rightarrow> (Ok v,t))))"

definition store :: "access_violation_handler option \<Rightarrow> memory_chunk \<Rightarrow> u64 \<Rightarrow> val \<Rightarrow>
  runtime_state \<Rightarrow> unit access_result" where
"store h chunk a v s = (
  let (x,t) = translate h Store a (chunk_size chunk) s; m = memory t
  in case x of Err e \<Rightarrow> (Err e,t) | Ok buf \<Rightarrow>
    (let k = buffer_block buf; addr = of_nat (buffer_offset buf) in
     case RBT.lookup (blocks m) k of None \<Rightarrow> (Err InvalidInstruction,t) | Some b \<Rightarrow>
       (case storev chunk (block_mem b) addr v of None \<Rightarrow> (Err InvalidInstruction,t)
        | Some f \<Rightarrow> (let b' = update_bytes b addr (chunk_size chunk) f
          in (Ok (),t\<lparr>memory := m\<lparr>blocks := RBT.insert k b' (blocks m)\<rparr>\<rparr>)))))"

end
