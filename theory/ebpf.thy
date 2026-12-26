section \<open> ebpf \<close>

theory ebpf
imports
  Main
  rBPFCommType rBPFSyntax
begin

text \<open> Number of scratch registers \<close>
definition SCRATCH_REGS :: nat where
"SCRATCH_REGS = 4"

definition INSN_SIZE :: nat where 
"INSN_SIZE = 8"

abbreviation "VIRTUAL_ADDRESS_BITS :: nat \<equiv> 32"
abbreviation "MM_REGION_SIZE :: u64 \<equiv> 0x100000000"
abbreviation "MM_RODATA_START :: u64 \<equiv> 0"
abbreviation "MM_BYTECODE_START :: u64 \<equiv> MM_REGION_SIZE"
abbreviation "MM_HEAP_START :: u64 \<equiv> 0x300000000"
abbreviation "MM_INPUT_START :: u64 \<equiv> 0x400000000"
abbreviation "MM_STACK_START:: u64 \<equiv> 0x200000000"

(*
consts program_vm_addr::u64 *)

type_synonym func_key = u32

type_synonym func_val = u64

type_synonym func_map = "(func_key, func_val) map"

definition init_func_map :: "func_map" where
"init_func_map = (\<lambda> _. None)"

(*
consts fm::func_map *)

definition get_function_registry ::"func_key \<Rightarrow> func_map \<Rightarrow> func_val option" where
"get_function_registry key fm = fm key"

end