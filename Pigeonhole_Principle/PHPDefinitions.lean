module

public import Pigeonhole_Principle.WitnessSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def ModelsPHP (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + 2)), θ.IsSigma n →
    ∀ v : Fin p → M, ∀ b : M, ¬ FormulaInjection θ v (b + 1) b

namespace FormulaInjection

theorem restrict {p : ℕ} {θ : FOFormula (p + 2)} {v : Fin p → M}
    {a a' b : M} (hinj : FormulaInjection θ v a b) (ha : a' ≤ a) :
    FormulaInjection θ v a' b := by
  refine ⟨fun x hx ↦ hinj.1 x (lt_of_lt_of_le hx ha), ?_⟩
  intro x hx x' hx' y hy y' hy' hxy hx'y'
  exact hinj.2 x (lt_of_lt_of_le hx ha) x' (lt_of_lt_of_le hx' ha)
    y hy y' hy' hxy hx'y'

theorem target_pos_of_source_pos {p : ℕ} {θ : FOFormula (p + 2)}
    {v : Fin p → M} {a b : M} (hinj : FormulaInjection θ v a b) (ha : 0 < a) :
    0 < b := by
  obtain ⟨y, hy, _hrel⟩ := hinj.1 0 ha
  exact lt_of_le_of_lt zero_le hy

end FormulaInjection

theorem ModelsPHP.impliesWPHP {n : ℕ} (hPHP : ModelsPHP n M) : ModelsWPHP n M := by
  intro p θ hθ v h hh hinj
  have hone : (1 : M) ≤ h := by simpa only [zero_add] using add_one_le_iff.mpr hh
  have hshort : h + 1 ≤ 2 * h := by
    calc
      h + 1 ≤ h + h := add_le_add_right hone h
      _ = 2 * h := by ring
  exact hPHP θ hθ v h (hinj.restrict hshort)

theorem exists_formulaInjection_of_not_modelsPHP {n : ℕ} (hnot : ¬ ModelsPHP n M) :
    ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma n ∧
      ∃ v : Fin p → M, ∃ b : M, 0 < b ∧ FormulaInjection θ v (b + 1) b := by
  classical
  unfold ModelsPHP at hnot
  push Not at hnot
  obtain ⟨p, θ, hθ, v, b, hinj⟩ := hnot
  exact ⟨p, θ, hθ, v, b,
    hinj.target_pos_of_source_pos (lt_of_le_of_lt zero_le (ExpArith.lt_add_one b)), hinj⟩

end Pigeonhole_Principle
