module

public import Pigeonhole_Principle.OracleTuringMachine

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem operation_of_instruction (hI0 : ModelsISigma 0 M ∅) {e c op arg : M}
    (h : instruction e c = mPair op arg) : operation e c = op := by
  rw [operation, h, mUnpair1_mPair hI0]

theorem payload_of_instruction (hI0 : ModelsISigma 0 M ∅) {e c op arg : M}
    (h : instruction e c = mPair op arg) : payload e c = arg := by
  rw [payload, h, mUnpair2_mPair hI0]

theorem instruction_of_table (hI0 : ModelsISigma 0 M ∅) {K T N : M} {F : M → M}
    (hT : ∀ j < N, seqAt K T j = F j) (c : M)
    (hc : 2 * state c + bitM (rightTape c) 0 < N) :
    instruction (mPair K T) c = F (2 * state c + bitM (rightTape c) 0) := by
  rw [instruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact hT _ hc

theorem next_writeRight (hI0 : ModelsISigma 0 M ∅) {e q l r b q' : M}
    (hq : q ≠ 0) (hb : b = 0 ∨ b = 1)
    (hi : instruction e (configuration q l r) = mPair b q') :
    next Z e (configuration q l r) = moveRight q' l r b := by
  classical
  have hop := operation_of_instruction hI0 hi
  have harg := payload_of_instruction hI0 hi
  rcases hb with rfl | rfl <;>
    norm_num [next, ordinaryNext, state_configuration hI0, leftTape_configuration hI0,
      rightTape_configuration hI0, hq, hop, harg]

theorem next_writeLeft (hI0 : ModelsISigma 0 M ∅) {e q l r b q' : M}
    (hq : q ≠ 0) (hb : b = 0 ∨ b = 1)
    (hi : instruction e (configuration q l r) = mPair (2 + b) q') :
    next Z e (configuration q l r) = moveLeft q' l r b := by
  classical
  have hop := operation_of_instruction hI0 hi
  have harg := payload_of_instruction hI0 hi
  rcases hb with rfl | rfl <;>
    norm_num [next, ordinaryNext, state_configuration hI0, leftTape_configuration hI0,
      rightTape_configuration hI0, hq, hop, harg]

theorem next_writeStay (hI0 : ModelsISigma 0 M ∅) {e q l r b q' : M}
    (hq : q ≠ 0) (hb : b = 0 ∨ b = 1)
    (hi : instruction e (configuration q l r) = mPair (4 + b) q') :
    next Z e (configuration q l r) = writeStay q' l r b := by
  classical
  have hop := operation_of_instruction hI0 hi
  have harg := payload_of_instruction hI0 hi
  rcases hb with rfl | rfl <;>
    norm_num [next, ordinaryNext, state_configuration hI0, leftTape_configuration hI0,
      rightTape_configuration hI0, hq, hop, harg]

open Classical in
theorem next_query (hI0 : ModelsISigma 0 M ∅) {e q l r qyes qno : M}
    (hq : q ≠ 0)
    (hi : instruction e (configuration q l r) = mPair 6 (mPair qyes qno)) :
    next Z e (configuration q l r) =
      configuration (if r ∈ Z then qyes else qno) l r := by
  classical
  have hop := operation_of_instruction hI0 hi
  have harg := payload_of_instruction hI0 hi
  simp [next, state_configuration hI0, leftTape_configuration hI0,
    rightTape_configuration hI0, hq, hop, harg, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem next_halt (hI0 : ModelsISigma 0 M ∅) {e q l r arg : M}
    (hq : q ≠ 0) (hi : instruction e (configuration q l r) = mPair 7 arg) :
    next Z e (configuration q l r) = configuration 0 l r := by
  classical
  have hop := operation_of_instruction hI0 hi
  have harg := payload_of_instruction hI0 hi
  norm_num [next, ordinaryNext, state_configuration hI0, leftTape_configuration hI0,
    rightTape_configuration hI0, hq, hop, harg]

end Pigeonhole_Principle.OracleTuring
