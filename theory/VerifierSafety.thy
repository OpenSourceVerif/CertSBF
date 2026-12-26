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

lemma verifier_step_safe: "verify_one ins l pc len sv fr reject_unregistered_static_syscalls \<Longrightarrow>
  step (length l) (of_nat pc) ins rs m ss sv fm syscalls program_vm_addr (cur_cu+1) remain_cu \<noteq> BPF_Err"
  apply (cases ins; simp add: verify_one_def Let_def
    eval_neg32_def eval_neg64_def eval_hor64_def eval_pqr64_2_def
    split: option.split prod.split pqrop2.split)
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