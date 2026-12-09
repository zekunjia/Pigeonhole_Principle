module

public import Pigeonhole_Principle.RamseyArityLifting

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem not_modelsFRTFixedColors_of_not_pairs {r n : ℕ} (hr : 2 ≤ r)
    (hI0 : ModelsISigma 0 M ∅) (hnot : ¬ ModelsFRTTwoPairs n M)
    {k : M} (hk : 2 ≤ k) : ¬ ModelsFRTFixedColors r n M k := by
  cases r with
  | zero => omega
  | succ r => cases r with
    | zero => omega
    | succ r => exact fun h ↦ hnot (modelsFRTTwoPairs_of_fixedColors r hI0 hk h)

theorem PairCounterexample.not_modelsFRTFixedColors {n : ℕ} {θ : FOFormula 4}
    (hθ : θ.IsSigma n) {a : M} (h : PairCounterexample θ a)
    (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 2 ≤ r)
    {k : M} (hk : 2 ≤ k) : ¬ ModelsFRTFixedColors r n M k :=
  not_modelsFRTFixedColors_of_not_pairs hr hI0 (h.not_modelsFRTTwoPairs hθ) hk

theorem PairCounterexample.not_modelsFRT {n : ℕ} {θ : FOFormula 4}
    (hθ : θ.IsSigma n) {a : M} (h : PairCounterexample θ a)
    (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 2 ≤ r) : ¬ ModelsFRT r n M := by
  intro hF
  exact h.not_modelsFRTFixedColors hθ hI0 hr (k := (2 : M)) le_rfl
    (hF.fixedColors ExpArith.two_pos)

end Pigeonhole_Principle
