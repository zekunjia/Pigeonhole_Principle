module

public import Pigeonhole_Principle.HalfConcentration
public import Pigeonhole_Principle.PointWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem HalfConcentrated.total {S : WitnessSystem n M}
    (hhalf : S.HalfConcentrated) (hI0 : ModelsISigma 0 M ∅) : S.Total := by
  intro x hx
  by_contra hnone
  obtain ⟨μ, hpoint, hnorm⟩ := CodedWeight.exists_point hI0 S.bound S.code x hx.1 hx.2
  have hpos : 0 < μ.norm := by rw [hnorm]; exact zero_lt_one
  obtain ⟨W, E, hrem, hsmall⟩ := hhalf μ hpos
  have hcard : cardMask μ.copyBound E = μ.norm := by
    apply cardMask_congr_of_one_iff hI0
    intro p hp
    rw [hrem.2 p hp]
    constructor
    · exact And.left
    · intro hbit
      refine ⟨hbit, ?_⟩
      rintro ⟨z, _, hrel⟩
      rw [hpoint.owner_eq hp hbit] at hrel
      exact hnone ⟨z, hrel⟩
  rw [hcard, hnorm, mul_one] at hsmall
  exact (not_lt_of_ge one_le_two) hsmall

theorem Concentrated.total {S : WitnessSystem n M}
    (h : S.Concentrated) (hI0 : ModelsISigma 0 M ∅) : S.Total :=
  h.halfConcentrated.total hI0

theorem RowConcentrated.total {S : WitnessSystem n M}
    (h : S.RowConcentrated) (hI0 : ModelsISigma 0 M ∅) : S.Total :=
  (h.concentrated hI0).total hI0

end WitnessSystem

end Pigeonhole_Principle
