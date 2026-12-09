module

public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

namespace Pigeonhole_Principle

universe u

theorem exists_uniform_forall_exists_matrix {n p : ℕ}
    (α : FOFormula p) (hα : α.IsPi (n + 2)) :
    ∃ ρ : FOFormula (p + 2), ρ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M),
        FOHolds α v ↔ ∀ x : M, ∃ z : M,
          FOHolds ρ (Fin.snoc (Fin.snoc v x) z) := by
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_negative_matrix.{u} α hα
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_negative_matrix.{u} θ hθ
  refine ⟨ρ, hρ, fun M _ hI0 v ↦ ?_⟩
  constructor
  · intro ha x
    apply (hρiff M hI0 (Fin.snoc v x)).mp
    intro hx
    exact (hθiff M hI0 v).mpr ⟨x, hx⟩ ha
  · intro h
    by_contra ha
    obtain ⟨x, hx⟩ := (hθiff M hI0 v).mp ha
    exact (hρiff M hI0 (Fin.snoc v x)).mpr (h x) hx

theorem exists_uniform_two_block_pi_formula {n p : ℕ}
    (α : FOFormula p) (hα : α.IsPi (n + 2)) :
    ∃ ρ : FOFormula (p + 2), ρ.IsPi n ∧ ρ.ex.all.IsPi (n + 2) ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M), FOHolds α v ↔ FOHolds ρ.ex.all v := by
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_forall_exists_matrix.{u} α hα
  refine ⟨ρ, hρ, (L2Formula.IsPi.of_isSigma (L2Formula.IsSigma.of_isPi hρ).ex).all,
    fun M _ hI0 v ↦ ?_⟩
  simpa only [FOHolds, L2Formula.holds_all, L2Formula.holds_ex] using hρiff M hI0 v

theorem exists_uniform_exists_forall_negative_matrix {n p : ℕ}
    (β : FOFormula p) (hβ : β.IsSigma (n + 2)) :
    ∃ ρ : FOFormula (p + 2), ρ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M),
        FOHolds β v ↔ ∃ x : M, ∀ z : M,
          ¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z) := by
  obtain ⟨α, hα, hαiff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{u} hβ
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_forall_exists_matrix.{u} α hα
  refine ⟨ρ, hρ, fun M _ hI0 v ↦ ?_⟩
  have hneg : (¬ FOHolds β v) ↔ ∀ x : M, ∃ z : M,
      FOHolds ρ (Fin.snoc (Fin.snoc v x) z) :=
    (hαiff M v (emptySetAssignment M)).symm.trans (hρiff M hI0 v)
  simpa only [not_not, not_forall, not_exists] using not_congr hneg

end Pigeonhole_Principle
