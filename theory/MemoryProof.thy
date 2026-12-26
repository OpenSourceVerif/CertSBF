theory MemoryProof
imports MemoryAccess
begin

lemma store_buffer_bounds:
  "vm_to_host_buffer r Store a n = Some b \<Longrightarrow>
   buffer_block b = host_block r \<and> buffer_offset b + n \<le> host_offset r + mutable_len r"
  by (auto simp: vm_to_host_buffer_def valid_access_def split: if_splits)

lemma immutable_store:
  "0 < n \<Longrightarrow> vm_to_host_buffer (make_immutable r) Store a n = None"
  by (simp add: vm_to_host_buffer_def valid_access_def make_immutable_def)

lemma update_bytes_lookup:
  "block_mem (update_bytes b a n f) x =
   (if unat x < block_len b \<and> unat a \<le> unat x \<and> unat x < unat a + n
    then Some (Option.the (f x)) else block_mem b x)"
proof -
  have lookup: "RBT.lookup
      (fold (\<lambda>i. RBT.insert i (Option.the (f (of_nat i)))) xs bs) (unat x) =
      (if unat x \<in> List.set xs then Some (Option.the (f x)) else RBT.lookup bs (unat x))"
    for xs bs
    by (induction xs arbitrary: bs) (auto simp: of_nat_unat)
  show ?thesis
    by (auto simp: block_mem_def update_bytes_def lookup split: if_splits)
qed

end
