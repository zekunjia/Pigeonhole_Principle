module

public import Pigeonhole_Principle.GeneralizedPigeonhole

@[expose] public section

namespace Pigeonhole_Principle

def FormulaDomainInjection {M : Type*} [ExpArith M] {p : ℕ}
    (θ : FOFormula (p + 2)) (v : Fin p → M) (b : M) : Prop :=
  (∀ x : M, ∃ y < b, FOHolds θ (Fin.snoc (Fin.snoc v x) y)) ∧
    ∀ x x' : M, ∀ y < b, ∀ y' < b,
      FOHolds θ (Fin.snoc (Fin.snoc v x) y) →
        FOHolds θ (Fin.snoc (Fin.snoc v x') y') → (x = x' ↔ y = y')

/-- The cardinality scheme excludes Σₙ-definable injections from the whole model into a
bounded initial segment. -/
def ModelsCARD (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + 2)), θ.IsSigma n →
    ∀ v : Fin p → M, ∀ b : M, ¬ FormulaDomainInjection θ v b

theorem FormulaDomainInjection.restrict {M : Type*} [ExpArith M] {p : ℕ}
    {θ : FOFormula (p + 2)} {v : Fin p → M} {b : M}
    (h : FormulaDomainInjection θ v b) (a : M) : FormulaInjection θ v a b :=
  ⟨fun x _hx ↦ h.1 x, fun x _hx x' _hx' y hy y' hy' ↦ h.2 x x' y hy y' hy'⟩

theorem modelsCARD_of_gphp {n : ℕ} {M : Type*} [ExpArith M]
    (h : ModelsGPHP n M) : ModelsCARD n M := by
  intro p θ hθ v b hinj
  obtain ⟨a, ha⟩ := h θ hθ b
  exact ha v (hinj.restrict a)

end Pigeonhole_Principle
