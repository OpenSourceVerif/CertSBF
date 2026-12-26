section \<open> vm_state \<close>

theory vm_state
imports
  Main
  MemoryAccess
begin

(*
context_object_pointer maybe context should be global *)

subsection  \<open> A call frame used for function calls inside the Interpreter \<close>

record CallFrame = (*  /// The caller saved registers
    pub caller_saved_registers: [u64; ebpf::SCRATCH_REGS],
*)
caller_saved_registers :: "u64 list"
frame_pointer :: u64
target_pc :: u64

type_synonym reg_map = "bpf_ireg \<Rightarrow> u64"

record stack_state =
  call_depth :: u64
  call_frames :: "CallFrame list"

type_synonym syscall =
  "access_violation_handler \<Rightarrow> reg_map \<Rightarrow> runtime_state \<Rightarrow> u64 access_result"
type_synonym syscall_map = "(func_key, syscall) map"

record vm_environment =
  executable :: executable_layout
  function_registry :: func_map
  syscalls :: syscall_map
  on_violation :: access_violation_handler

record machine_state =
  machine_pc :: u64
  machine_regs :: reg_map
  machine_stack :: stack_state
  runtime :: runtime_state

datatype (plugins del: transfer) bpf_state =
    BPF_OK machine_state
  | BPF_Success u64 machine_state
  | BPF_Error ebpf_error machine_state
  | BPF_Err

end
