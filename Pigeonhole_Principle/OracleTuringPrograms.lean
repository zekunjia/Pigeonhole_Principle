module

public import Pigeonhole_Principle.OracleTuringMachine
public import Pigeonhole_Principle.LowerBaseArithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def finiteTable (K : M) : {n : ℕ} → (Fin n → M) → M
  | 0, _ => 0
  | n + 1, v => finiteTable K (fun i ↦ v i.castSucc) + exp2 (K * (n : M)) * v (Fin.last n)

theorem finiteTable_spec (hI0 : ModelsISigma 0 M ∅) (K : M) {n : ℕ}
    (v : Fin n → M) (hv : ∀ i, v i < exp2 K) :
    finiteTable K v < exp2 (K * (n : M)) ∧
      ∀ i : Fin n, seqAt K (finiteTable K v) (i.val : M) = v i := by
  induction n with
  | zero => exact ⟨by simp [finiteTable, exp2_zero], fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨hb, hs⟩ := ih (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc)
    obtain ⟨hb', hn, hp⟩ := seqAt_append hI0 hb (hv (Fin.last n))
    refine ⟨by simpa only [finiteTable, Nat.cast_succ] using hb', ?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [finiteTable, Fin.val_last] using hn
    | cast i =>
      exact (hp (i.val : M) (ExpArith.natCast_strictMono i.isLt)).trans (hs i)

noncomputable def programOfTable (K : M) {n : ℕ} (v : Fin n → M) : M :=
  mPair K (finiteTable K v)

theorem instruction_programOfTable (hI0 : ModelsISigma 0 M ∅) (K : M) {n : ℕ}
    (v : Fin n → M) (hv : ∀ i, v i < exp2 K) (q l r : M) (i : Fin n)
    (hi : (i.val : M) = 2 * q + bitM r 0) :
    instruction (programOfTable K v) (configuration q l r) = v i := by
  simp only [instruction, programOfTable, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
    state_configuration hI0, rightTape_configuration hI0, ← hi]
  exact (finiteTable_spec hI0 K v hv).2 i

theorem inputTape_zero : inputTape (0 : M) = 0 := by
  simp [inputTape, exp2_zero, subM_self]

theorem inputTape_succ (x : M) : inputTape (x + 1) = 2 * inputTape x + 1 :=
  lowerBaseLength_eq x

theorem divM_inputTape_succ (x : M) : divM (inputTape (x + 1)) 2 = inputTape x :=
  (divM_eq_and_modM_eq (inputTape_succ x) (show (1 : M) < 2 by exact one_lt_two)).1

theorem bitM_inputTape_succ (x : M) : bitM (inputTape (x + 1)) 0 = 1 := by
  have hd : divM (inputTape (x + 1)) 1 = inputTape (x + 1) :=
    (divM_eq_and_modM_eq (q := inputTape (x + 1)) (r := 0) (by simp) zero_lt_one).1
  rw [bitM_def, exp2_zero, hd]
  exact (divM_eq_and_modM_eq (inputTape_succ x) (show (1 : M) < 2 by exact one_lt_two)).2

noncomputable def eraseRows : Fin 4 → M := ![0, 0, mPair 7 0, mPair 0 1]
noncomputable def eraseWidth : M := mPair 7 0 + mPair 0 1
noncomputable def eraseProgram : M := programOfTable eraseWidth eraseRows

theorem eraseRows_lt : ∀ i : Fin 4, (eraseRows (M := M) i) < exp2 eraseWidth := by
  intro i
  fin_cases i
  · exact exp2_pos _
  · exact exp2_pos _
  · exact lt_of_le_of_lt le_self_add (lt_exp2 _)
  · exact lt_of_le_of_lt le_add_self (lt_exp2 _)

theorem instruction_erase_zero (hI0 : ModelsISigma 0 M ∅) :
    instruction (eraseProgram : M) (configuration 1 0 0) = mPair 7 0 := by
  exact instruction_programOfTable hI0 eraseWidth eraseRows eraseRows_lt 1 0 0 2
    (by simp [bitM_zero])

theorem instruction_erase_succ (hI0 : ModelsISigma 0 M ∅) (x : M) :
    instruction (eraseProgram : M) (configuration 1 0 (inputTape (x + 1))) = mPair 0 1 := by
  exact instruction_programOfTable hI0 eraseWidth eraseRows eraseRows_lt 1 0 (inputTape (x + 1)) 3
    (by simp [bitM_inputTape_succ]; norm_num)

theorem next_erase_zero (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    next Z eraseProgram (configuration 1 0 0) = configuration 0 0 0 := by
  have hi := instruction_erase_zero hI0
  have hop : operation eraseProgram (configuration (1 : M) 0 0) = 7 := by
    rw [operation, hi, mUnpair1_mPair hI0]
  have hp : payload eraseProgram (configuration (1 : M) 0 0) = 0 := by
    rw [payload, hi, mUnpair2_mPair hI0]
  norm_num [next, state_configuration hI0, hop, ordinaryNext, hp,
    leftTape_configuration hI0, rightTape_configuration hI0]

theorem next_erase_succ (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (x : M) :
    next Z eraseProgram (configuration 1 0 (inputTape (x + 1))) =
      configuration 1 0 (inputTape x) := by
  have hi := instruction_erase_succ hI0 x
  have hop : operation eraseProgram (configuration (1 : M) 0 (inputTape (x + 1))) = 0 := by
    rw [operation, hi, mUnpair1_mPair hI0]
  have hp : payload eraseProgram (configuration (1 : M) 0 (inputTape (x + 1))) = 1 := by
    rw [payload, hi, mUnpair2_mPair hI0]
  norm_num [next, state_configuration hI0, hop, ordinaryNext, hp, moveRight,
    leftTape_configuration hI0, rightTape_configuration hI0, divM_inputTape_succ]

end Pigeonhole_Principle.OracleTuring
