module

public import Pigeonhole_Principle.WeightedConcentration
public import Pigeonhole_Principle.WitnessWeightSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

def HalfConcentrated (S : WitnessSystem n M) : Prop :=
  ∀ μ : CodedWeight S.bound S.code, 0 < μ.norm →
    ∃ W E : M, S.IsWeightedRemaining μ W E ∧
      2 * cardMask μ.copyBound E < μ.norm

def RowHalfConcentrated (S : WitnessSystem n M) : Prop :=
  ∀ K c : M, c < exp2 (K * S.bound) →
    ∀ L d : M, CodedRowSum S.bound S.code K c L d → 0 < seqAt L d S.bound →
      ∃ W H J e : M, S.IsRemaining W H ∧
        CodedRowSum S.bound H K c J e ∧
        2 * seqAt J e S.bound < seqAt L d S.bound

theorem Concentrated.halfConcentrated {S : WitnessSystem n M}
    (h : S.Concentrated) : S.HalfConcentrated := by
  intro μ hμ
  simpa only [Nat.cast_ofNat] using h μ hμ 2 (by decide)

theorem RowConcentrated.rowHalfConcentrated {S : WitnessSystem n M}
    (h : S.RowConcentrated) : S.RowHalfConcentrated := by
  intro K c hc L d hd hpos
  simpa only [Nat.cast_ofNat] using h K c hc L d hd hpos 2 (by decide)

end WitnessSystem

end Pigeonhole_Principle
