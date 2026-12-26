theory MemoryMapping
imports MemoryRegion
begin

record executable_layout =
  text_section :: bpf_bin
  text_section_vaddr :: u64
  ro_section :: "u8 list"
  ro_section_vaddr :: u64
  entry_pc :: u64

definition raw_layout :: "SBPFV \<Rightarrow> u64 \<Rightarrow> bpf_bin \<Rightarrow> executable_layout" where
"raw_layout v base prog = \<lparr>text_section = prog, text_section_vaddr = base,
  ro_section = prog, ro_section_vaddr =
    (if enable_lower_rodata_vaddr v then MM_RODATA_START else MM_BYTECODE_START),
  entry_pc = 0\<rparr>"

type_synonym region_table = "(nat \<times> memory_region) list"

text \<open>An absent index below aligned_regions denotes the empty slot at that
  index. The unaligned suffix is dense. Only initialized mappings are used.\<close>
record memory_mapping =
  regions :: region_table
  blocks :: memory_store
  aligned_regions :: nat
  config :: vm_config
  mapping_version :: SBPFV

definition slot_size :: "vm_config \<Rightarrow> nat" where
"slot_size cfg = 2 ^ slot_bits cfg"

definition region_end :: "memory_region \<Rightarrow> nat" where
"region_end r = min (2^64 - 1) (unat (vm_addr r) + region_len r)"

definition in_slot :: "vm_config \<Rightarrow> nat \<Rightarrow> memory_region \<Rightarrow> bool" where
"in_slot cfg i r =
  (unat (vm_addr r) = i * slot_size cfg \<and> region_len r \<le> slot_size cfg)"

fun index_regions :: "vm_config \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> memory_region list \<Rightarrow> region_table" where
"index_regions cfg pad i [] = []" |
"index_regions cfg pad i (r#rs) =
  (let j = max i (min pad (unat (vm_addr r) div slot_size cfg))
   in (j,r) # index_regions cfg pad (Suc j) rs)"

fun layout_error :: "vm_config \<Rightarrow> memory_store \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
  region_table \<Rightarrow> nat option" where
"layout_error cfg bs prefix next lower [] = None" |
"layout_error cfg bs prefix next lower ((i,r)#rs) =
  (if lower > unat (vm_addr r) \<or> i < next \<or> i > max next prefix \<or>
      \<not> valid_region bs r \<or> (i < prefix \<and> \<not> in_slot cfg i r)
   then Some i else layout_error cfg bs prefix (Suc i) (region_end r) rs)"

definition wf_memory_mapping :: "memory_mapping \<Rightarrow> bool" where
"wf_memory_mapping m = (slot_bits (config m) < 64 \<and>
   layout_error (config m) (blocks m) (aligned_regions m) 0 0 (regions m) = None \<and>
   list_all (\<lambda>p. fst p < aligned_regions m \<or>
     aligned_memory_regions (mapping_version m) \<le> aligned_regions m) (regions m))"

definition initialize :: "vm_config \<Rightarrow> SBPFV \<Rightarrow> bool \<Rightarrow> memory_region list \<Rightarrow>
  memory_store \<Rightarrow> (memory_mapping, ebpf_error) Result" where
"initialize cfg v pad rs bs = (
  let required = aligned_memory_regions v;
      slots = (if pad then required else 0);
      xs = index_regions cfg slots 0 (sort_key vm_addr rs);
      prefix = (case List.find (\<lambda>(i,r). \<not> in_slot cfg i r) xs of
        None \<Rightarrow> max slots (if xs = [] then 0 else Suc (fst (last xs))) | Some p \<Rightarrow> fst p);
      m = \<lparr>regions = xs, blocks = bs, aligned_regions = prefix,
           config = cfg, mapping_version = v\<rparr>
  in if slot_bits cfg \<ge> 64 then Err (InvalidMemoryRegion 0)
     else case layout_error cfg bs prefix 0 0 xs of
       Some i \<Rightarrow> Err (InvalidMemoryRegion i)
     | None \<Rightarrow> if wf_memory_mapping m then Ok m else Err (InvalidMemoryRegion prefix))"

definition region_at :: "memory_mapping \<Rightarrow> nat \<Rightarrow> memory_region option" where
"region_at m i = (case map_of (regions m) i of
   Some r \<Rightarrow> Some r | None \<Rightarrow> if i < aligned_regions m then
     Some (new_empty (of_nat (i * slot_size (config m)))) else None)"

definition find_aligned_region :: "memory_mapping \<Rightarrow> u64 \<Rightarrow> (nat \<times> memory_region) option" where
"find_aligned_region m a = (
  let i = unat a div slot_size (config m)
  in if i < aligned_regions m then map_option (Pair i) (region_at m i) else None)"

definition find_unaligned_region :: "memory_mapping \<Rightarrow> u64 \<Rightarrow> (nat \<times> memory_region) option" where
"find_unaligned_region m a =
  List.find (\<lambda>(i,r). aligned_regions m \<le> i \<and> vm_addr r \<le> a) (rev (regions m))"

text \<open>A candidate outside its current length can still be grown by a handler.\<close>
definition find_region :: "memory_mapping \<Rightarrow> u64 \<Rightarrow> (nat \<times> memory_region) option" where
"find_region m a = (
  let x = find_aligned_region m a; y = find_unaligned_region m a
  in case x of None \<Rightarrow> y | Some (i,r) \<Rightarrow>
    if unat a < region_end r \<or> y = None then x else y)"

definition map_memory ::
  "memory_mapping \<Rightarrow> access_type \<Rightarrow> u64 \<Rightarrow> nat \<Rightarrow> host_buffer option" where
"map_memory m kind a n = (
  let translate = (\<lambda>candidate. case candidate of None \<Rightarrow> None
          | Some (i,r) \<Rightarrow> vm_to_host_buffer r kind a n)
  in case translate (find_aligned_region m a) of Some b \<Rightarrow> Some b
     | None \<Rightarrow> translate (find_unaligned_region m a))"

definition region_max_len :: "memory_mapping \<Rightarrow> nat \<Rightarrow> memory_region \<Rightarrow> nat" where
"region_max_len m i r = (
  let limit = (case region_at m (Suc i) of None \<Rightarrow> 2^64 - 1 | Some s \<Rightarrow> unat (vm_addr s));
      n = limit - unat (vm_addr r)
  in if i < aligned_regions m then min n (slot_size (config m)) else n)"

definition replace_region ::
  "memory_mapping \<Rightarrow> nat \<Rightarrow> memory_region \<Rightarrow> (memory_mapping, ebpf_error) Result" where
"replace_region m i r = (
  let err = Err (InvalidMemoryRegion i);
      xs = sort_key fst ((i,r) # filter (\<lambda>p. fst p \<noteq> i) (regions m));
      m' = m\<lparr>regions := xs\<rparr>
  in case region_at m i of None \<Rightarrow> err | Some old \<Rightarrow>
    if vm_addr old = vm_addr r \<and> wf_memory_mapping m' then Ok m' else err)"

text \<open>Block ids 0, 1 and 2 hold the merged read-only section, stack and heap.
  Input slices may share blocks. Instruction fetch uses text_section separately.\<close>
definition create_memory_mapping ::
  "vm_config \<Rightarrow> SBPFV \<Rightarrow> executable_layout \<Rightarrow> memory_block \<Rightarrow> memory_region list \<Rightarrow>
   memory_store \<Rightarrow> (memory_mapping, ebpf_error) Result" where
"create_memory_mapping cfg v exe heap inputs bs = (
  let ro = data_block (ro_section exe);
      ro_r = new_region (ro_section_vaddr exe) 0 0 (block_len ro) False;
      spare = new_empty (if enable_lower_rodata_vaddr v then MM_BYTECODE_START else MM_RODATA_START);
      stack = zero_block (stack_size cfg);
      all_blocks = RBT.insert 0 ro (RBT.insert 1 stack (RBT.insert 2 heap bs))
  in initialize cfg v True
    ([ro_r, spare, new_region MM_STACK_START 1 0 (block_len stack) True,
      new_region MM_HEAP_START 2 0 (block_len heap) True] @ inputs) all_blocks)"

end
