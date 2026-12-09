module

public import Pigeonhole_Principle.WitnessSystems

@[expose] public section

namespace Pigeonhole_Principle

/-- For each Σₙ formula and target bound b, some initial segment admits no injection into [0,
b) defined by that formula with any parameters. -/
def ModelsGPHP (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + 2)), θ.IsSigma n →
    ∀ c : M, ∃ y : M, ∀ v : Fin p → M, ¬ FormulaInjection θ v y c

theorem modelsGPHP_of_wphp {n : ℕ} {M : Type*} [ExpArith M]
    (hW : ModelsWPHP n M) : ModelsGPHP n M := by
  intro p θ hθ c
  by_cases hc : c = 0
  · subst c
    refine ⟨1, fun v h ↦ ?_⟩
    obtain ⟨y, hy, _⟩ := h.1 0 zero_lt_one
    exact not_lt_of_ge (zero_le : (0 : M) ≤ y) hy
  · exact ⟨2 * c, fun v ↦ hW θ hθ v c (lt_of_le_of_ne zero_le (Ne.symm hc))⟩

end Pigeonhole_Principle
