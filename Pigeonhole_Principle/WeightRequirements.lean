module

public import Pigeonhole_Principle.WeightRowFamilies
public import Pigeonhole_Principle.WitnessWeightSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def WeightRequirementResult {n : ℕ} (S : WitnessSystem n M)
    (R : RawWeightFamily M) (k : ℕ) (D Ebad : M) : Prop :=
  ∃ W H J Kout cout : M, S.IsRemaining W H ∧
    ∀ i < D,
      CodedRowSum S.bound H (R.entry 0 i) (R.entry 1 i) J (seqAt Kout cout i) ∧
      (bitM Ebad i ≠ 1 → (k : M) * seqAt J (seqAt Kout cout i) S.bound <
        seqAt (R.entry 2 i) (R.entry 3 i) S.bound)

end Pigeonhole_Principle
