module

public import Pigeonhole_Principle.HalfConcentration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem concentrated_of_card_eq_zero {S : WitnessSystem n M}
    (hI0 : ModelsISigma 0 M ∅) (hempty : cardMask S.bound S.code = 0) :
    S.Concentrated := by
  intro μ hpos
  obtain ⟨p, hp, hbit, _⟩ := exists_least_bit hI0 μ.copyBound μ.copies hpos
  obtain ⟨hx, hmem⟩ := μ.mem_owner hp hbit
  have hlt := cardMask_lt_of_bit hI0 hx hmem
  rw [hempty] at hlt
  exact ((not_lt_of_ge zero_le) hlt).elim

theorem halfConcentrated_of_card_eq_zero {S : WitnessSystem n M}
    (hI0 : ModelsISigma 0 M ∅) (hempty : cardMask S.bound S.code = 0) :
    S.HalfConcentrated :=
  (concentrated_of_card_eq_zero hI0 hempty).halfConcentrated

end WitnessSystem

end Pigeonhole_Principle
