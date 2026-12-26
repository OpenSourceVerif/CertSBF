theory MemoryRegion
imports vm ebpf rustCommType "HOL-Library.RBT"
begin

datatype access_type = Load | Store
datatype region_name = Unallocated | Program | Stack | Heap | Input | Allocated
datatype ebpf_error =
    InvalidMemoryRegion nat
  | AccessViolation access_type u64 nat region_name
  | StackAccessViolation access_type u64 nat int
  | ExceededMaxInstructions | DivideByZero | DivideOverflow
  | UnsupportedInstruction | InvalidInstruction | ExecutionOverrun
  | CallDepthExceeded | CallOutsideTextSegment | SyscallError

fun chunk_size :: "memory_chunk \<Rightarrow> nat" where
"chunk_size M8 = 1" | "chunk_size M16 = 2" |
"chunk_size M32 = 4" | "chunk_size M64 = 8"

text \<open>Addresses into the same block alias, including overlapping slices.
  Absent bytes within a block read as zero. No host pointers enter the model.\<close>
type_synonym block_id = nat
record memory_block =
  block_len :: nat
  block_data :: "(nat, u8) rbt"

type_synonym memory_store = "(block_id, memory_block) rbt"

definition zero_block :: "nat \<Rightarrow> memory_block" where
"zero_block n = \<lparr>block_len = n, block_data = RBT.empty\<rparr>"

definition data_block :: "u8 list \<Rightarrow> memory_block" where
"data_block xs = \<lparr>block_len = length xs,
  block_data = RBT.bulkload (zip [0..<length xs] xs)\<rparr>"

definition block_mem :: "memory_block \<Rightarrow> mem" where
"block_mem b a = (if unat a < block_len b then
   Some (case RBT.lookup (block_data b) (unat a) of None \<Rightarrow> 0 | Some x \<Rightarrow> x)
  else None)"

definition update_bytes :: "memory_block \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow> mem \<Rightarrow> memory_block" where
"update_bytes b a n f = b\<lparr>block_data := fold
  (\<lambda>i. RBT.insert i (Option.the (f (of_nat i)))) [unat a..<unat a + n] (block_data b)\<rparr>"

record memory_region =
  vm_addr :: u64
  host_block :: block_id
  host_offset :: nat
  region_len :: nat
  mutable_len :: nat
  handler_payload :: "u16 option"

definition new_region :: "u64 \<Rightarrow> block_id \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> memory_region" where
"new_region a k off n writable =
  \<lparr>vm_addr = a, host_block = k, host_offset = off, region_len = n,
    mutable_len = (if writable then n else 0), handler_payload = None\<rparr>"

definition new_empty :: "u64 \<Rightarrow> memory_region" where
"new_empty a = new_region a 0 0 0 False"

definition make_immutable :: "memory_region \<Rightarrow> memory_region" where
"make_immutable r = r\<lparr>mutable_len := 0\<rparr>"

definition redirect :: "memory_region \<Rightarrow> block_id \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> memory_region" where
"redirect r k off n writable =
  (new_region (vm_addr r) k off n writable)\<lparr>handler_payload := handler_payload r\<rparr>"

definition valid_region :: "memory_store \<Rightarrow> memory_region \<Rightarrow> bool" where
"valid_region bs r = ((mutable_len r = 0 \<or> mutable_len r = region_len r) \<and>
  (region_len r = 0 \<or> (case RBT.lookup bs (host_block r) of None \<Rightarrow> False
    | Some b \<Rightarrow> host_offset r + region_len r \<le> block_len b \<and> block_len b < 2^64)))"

record host_buffer =
  buffer_block :: block_id
  buffer_offset :: nat

definition valid_access :: "memory_region \<Rightarrow> access_type \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow> bool" where
"valid_access r kind a n = (vm_addr r \<le> a \<and> n < 2^32 \<and>
  unat (a - vm_addr r) + n \<le> (case kind of Load \<Rightarrow> region_len r | Store \<Rightarrow> mutable_len r))"

definition vm_to_host_buffer ::
  "memory_region \<Rightarrow> access_type \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow> host_buffer option" where
"vm_to_host_buffer r kind a n =
  (if valid_access r kind a n then Some \<lparr>buffer_block = host_block r,
     buffer_offset = host_offset r + unat (a - vm_addr r)\<rparr>
   else None)"

end
