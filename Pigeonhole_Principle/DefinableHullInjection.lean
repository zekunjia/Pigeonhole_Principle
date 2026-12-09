module

public import Pigeonhole_Principle.DefinableHullLogic
public import Pigeonhole_Principle.GroundInjection

@[expose] public section

namespace Pigeonhole_Principle.DefinableHull

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]
    (S : SkolemPresentation n M) (hI0 : ModelsISigma 0 M ∅) (a : M)

theorem injectionMatrix_spec (hI : ModelsFirstOrderISigma n M)
    (ha : ∀ k : ℕ, (k : M) < a) :
    GroundInjection.IsInjectionInto
      (GroundInjection.MatrixGraph (GroundInjection.injectionMatrix.{u} S.graph S.graph_sigma)
        (parameter S hI0 a)) (parameter S hI0 a) ∧
      ∀ x y : DefinableHull S hI0 a,
        GroundInjection.MatrixGraph (GroundInjection.injectionMatrix.{u} S.graph S.graph_sigma)
          (parameter S hI0 a) x y →
        FOHolds S.graph ![parameter S hI0 a, y, x] := by
  exact GroundInjection.injectionMatrix_of_standard_coverage S.graph S.graph_sigma
    (modelsFirstOrderISigma S hI0 a hI) (parameter S hI0 a)
    (fun i x y ↦ graph_functional S hI0 a (parameter S hI0 a) i x y)
    (standard_coverage S hI0 a) (parameter_nonstandard S hI0 a ha)

theorem exists_injectionMatrix (hI : ModelsFirstOrderISigma n M)
    (ha : ∀ k : ℕ, (k : M) < a) :
    ∃ γ : FOFormula 4, γ.IsPi n ∧
      GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ (parameter S hI0 a))
        (parameter S hI0 a) :=
  ⟨GroundInjection.injectionMatrix.{u} S.graph S.graph_sigma,
    GroundInjection.injectionMatrix_isPi S.graph S.graph_sigma,
    (injectionMatrix_spec S hI0 a hI ha).1⟩

end Pigeonhole_Principle.DefinableHull
