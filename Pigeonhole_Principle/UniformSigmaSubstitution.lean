module

public import Pigeonhole_Principle.UniformBoundedHigher

@[expose] public section

namespace Pigeonhole_Principle

universe u

theorem exists_uniform_sigma_function_comp {n r p : ℕ}
    (φ : FOFormula r) (hφ : φ.IsSigma n)
    (F : Fin r → UniformBoundedFunction.{u} p) :
    ∃ ψ : FOFormula p, ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin p → M),
        FOHolds ψ v ↔ FOHolds φ (fun i ↦ (F i).eval v) := by
  obtain ⟨α, hα, hαiff⟩ := L2Formula.exists_isHier_not.{u} hφ
  obtain ⟨ψ, hψ, heq⟩ := exists_uniform_pi_function_comp.{u} α hα F
  obtain ⟨η, hη, hηiff⟩ := L2Formula.exists_isHier_not.{u} hψ
  refine ⟨η, hη, fun M _ hI0 v ↦ ?_⟩
  change η.Holds _ (emptySetAssignment M) ↔ _
  rw [hηiff M]
  change (¬ FOHolds ψ v) ↔ _
  rw [heq M hI0 v]
  change (¬ α.Holds _ (emptySetAssignment M)) ↔ _
  rw [hαiff M]
  exact not_not

end Pigeonhole_Principle
