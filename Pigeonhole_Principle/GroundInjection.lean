module

public import Pigeonhole_Principle.GroundInjectionFormulas

@[expose] public section

namespace Pigeonhole_Principle.GroundInjection

universe u

def MatrixGraph {M : Type u} [ExpArith M] (γ : FOFormula 4) (d x y : M) : Prop :=
  ∃ w : M, FOHolds γ ![d, x, y, w]

theorem exists_injectionMatrix {n : ℕ}
    (θ : FOFormula 3) (hθ : θ.IsSigma (n + 1)) :
    ∃ γ : FOFormula 4, γ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M) (d : M),
        EvaluationFunctional θ d → EvaluationCovers θ d →
          IsInjectionInto (MatrixGraph γ d) d ∧
          ∀ x y, MatrixGraph γ d x y → Eval θ d y x := by
  obtain ⟨χ, hχ, hχspec⟩ := exists_candidateFormula.{u} θ hθ
  obtain ⟨γ, hγ, hγiff⟩ := exists_leastCodeMatrix.{u} χ hχ
  refine ⟨γ, hγ, fun M _ hI d hfun hcover ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hcovered : ∀ x, ∃ q, Candidate χ d x q :=
    fun x ↦ ((hχspec M hI0 d x).2).mpr (hcover x)
  have hsound : ∀ x q, Candidate χ d x q →
      ExpArith.mUnpair1 q < d ∧ Eval θ d (ExpArith.mUnpair1 q) x :=
    fun x ↦ (hχspec M hI0 d x).1
  have hinj := leastCodeGraph_isInjectionInto hI hχ hcovered hsound hfun
  constructor
  · simpa only [IsInjectionInto, MatrixGraph, hγiff M hI d] using hinj
  · intro x y hxy
    exact (leastCodeGraph_sound hsound ((hγiff M hI d x y).mp hxy)).2

noncomputable def injectionMatrix {n : ℕ}
    (θ : FOFormula 3) (hθ : θ.IsSigma (n + 1)) : FOFormula 4 :=
  Classical.choose (exists_injectionMatrix.{u} θ hθ)

theorem injectionMatrix_isPi {n : ℕ}
    (θ : FOFormula 3) (hθ : θ.IsSigma (n + 1)) :
    (injectionMatrix.{u} θ hθ).IsPi n :=
  (Classical.choose_spec (exists_injectionMatrix.{u} θ hθ)).1

theorem injectionMatrix_spec {n : ℕ}
    (θ : FOFormula 3) (hθ : θ.IsSigma (n + 1))
    {M : Type u} [ExpArith M] (hI : ModelsFirstOrderISigma n M) (d : M)
    (hfun : EvaluationFunctional θ d) (hcover : EvaluationCovers θ d) :
    IsInjectionInto (MatrixGraph (injectionMatrix.{u} θ hθ) d) d ∧
      ∀ x y, MatrixGraph (injectionMatrix.{u} θ hθ) d x y → Eval θ d y x :=
  (Classical.choose_spec (exists_injectionMatrix.{u} θ hθ)).2 M hI d hfun hcover

theorem injectionMatrix_of_standard_coverage {n : ℕ}
    (θ : FOFormula 3) (hθ : θ.IsSigma (n + 1))
    {M : Type u} [ExpArith M] (hI : ModelsFirstOrderISigma n M) (d : M)
    (hfun : EvaluationFunctional θ d)
    (hcover : StandardEvaluationCovers θ d)
    (hd : ∀ e : ℕ, (e : M) < d) :
    IsInjectionInto (MatrixGraph (injectionMatrix.{u} θ hθ) d) d ∧
      ∀ x y, MatrixGraph (injectionMatrix.{u} θ hθ) d x y → Eval θ d y x :=
  injectionMatrix_spec θ hθ hI d hfun (hcover.bounded hd)

theorem exists_injectionMatrix_of_standard_coverage {n : ℕ}
    (θ : FOFormula 3) (hθ : θ.IsSigma (n + 1)) :
    ∃ γ : FOFormula 4, γ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M) (d : M),
        EvaluationFunctional θ d → StandardEvaluationCovers θ d →
          (∀ e : ℕ, (e : M) < d) →
          IsInjectionInto (MatrixGraph γ d) d ∧
            ∀ x y, MatrixGraph γ d x y → Eval θ d y x :=
  ⟨injectionMatrix.{u} θ hθ, injectionMatrix_isPi θ hθ,
    fun _ _ hI d hfun hcover hd ↦
      injectionMatrix_of_standard_coverage θ hθ hI d hfun hcover hd⟩

end Pigeonhole_Principle.GroundInjection
