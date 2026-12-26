section \<open> The Safety proof of the Interpreter in Solana rBPF \<close>

theory VerifierSafety
imports
  Main
  rBPFCommType rBPFSyntax vm_state vm Mem
  ebpf rBPFDecoder
  verifier Interpreter
begin

lemma cast_lemma4:
  "(ucast (i::i32) :: u32) = 0 \<Longrightarrow> i = 0"
  "(ucast (i::i32) :: u64) = 0 \<Longrightarrow> i = 0"
  "(scast (i::i32) :: u64) = 0 \<Longrightarrow> i = 0"
  "(scast (i::i32) :: i64) = 0 \<Longrightarrow> i = 0"
  apply (drule arg_cong[where f="ucast :: u32 \<Rightarrow> i32"], simp add: ucast_up_ucast_id is_up)
  apply (drule arg_cong[where f="ucast :: u64 \<Rightarrow> i32"], simp add: ucast_up_ucast_id is_up)
  apply (drule arg_cong[where f="scast :: u64 \<Rightarrow> i32"], simp add: scast_up_scast_id is_up)
  apply (drule arg_cong[where f="scast :: i64 \<Rightarrow> i32"], simp add: scast_up_scast_id is_up)
  done

lemma enter_function_safe [simp]: "enter_function env st npc \<noteq> BPF_Err"
  by (simp add: enter_function_def fail_def Let_def split: option.split prod.split)

lemma call_imm_safe [simp]: "call_imm env st src imm \<noteq> BPF_Err"
  by (simp add: call_imm_def fail_def next_state_def Let_def
      split: option.split prod.split Result.split)

lemma finish_alu_safe [simp]: "(finish_alu st e r \<noteq> BPF_Err) = (r \<noteq> NOK)"
  by (cases r; simp add: finish_alu_def fail_def next_state_def)

lemma verifier_step_safe:
  "verify_one ins l pc len (mapping_version (memory (runtime st))) fr reject_unregistered_static_syscalls \<Longrightarrow>
   step env st ins \<noteq> BPF_Err"
  apply (cases ins; simp add: step_def verify_one_def Let_def next_state_def fail_def
    eval_neg32_def eval_neg64_def eval_hor64_def eval_pqr64_2_def
    split: option.split prod.split Result.split pqrop2.split)
  subgoal for op dst src
    by (cases op; cases src; auto simp: eval_alu32_def eval_alu32_aux1_def
          eval_alu32_aux2_def eval_alu32_aux3_def check_imm_nonzero_def Let_def
          dest: cast_lemma4 split: if_splits)
  subgoal for dst imm
    by (auto simp: eval_le_def Let_def split: if_splits option.splits)
  subgoal for dst imm
    by (auto simp: eval_be_def Let_def split: if_splits option.splits)
  subgoal for op dst src
    by (cases op; cases src; auto simp: eval_alu64_def eval_alu64_aux1_def
          eval_alu64_aux2_def eval_alu64_aux3_def check_imm_nonzero_def Let_def
          dest: cast_lemma4 split: if_splits)
  subgoal for op dst src
    by (cases op; cases src; auto simp: eval_pqr32_def eval_pqr32_aux1_def
          eval_pqr32_aux2_def check_imm_nonzero_def Let_def dest: cast_lemma4 split: if_splits)
  subgoal for op dst src
    by (cases op; cases src; auto simp: eval_pqr64_def eval_pqr64_aux1_def
          eval_pqr64_aux2_def check_imm_nonzero_def Let_def dest: cast_lemma4 split: if_splits)
  done

end