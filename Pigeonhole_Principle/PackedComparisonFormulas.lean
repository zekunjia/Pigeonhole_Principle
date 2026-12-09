module

public import Pigeonhole_Principle.ComparisonFormulas
public import Pigeonhole_Principle.UniformPairFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_uniform_isSigma_pairFold {n p : ℕ}
    (φ : FOFormula (p + 2)) (hφ : φ.IsSigma n) :
    ∃ ψ : FOFormula (p + 1), ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (q : M),
        FOHolds ψ (Fin.snoc v q) ↔
          FOHolds φ (Fin.snoc (Fin.snoc v (mUnpair1 q)) (mUnpair2 q)) := by
  obtain ⟨α, hα, hαiff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{u} hφ
  obtain ⟨β, hβ, hβiff⟩ := exists_uniform_isPi_pairFold.{u} α hα
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} hβ
  refine ⟨ψ, hψ, fun M _ hI0 v q ↦ ?_⟩
  have hleft : FOHolds ψ (Fin.snoc v q) ↔ ¬ FOHolds β (Fin.snoc v q) :=
    hψiff M _ (emptySetAssignment M)
  have hright : FOHolds α (Fin.snoc (Fin.snoc v (mUnpair1 q)) (mUnpair2 q)) ↔
      ¬ FOHolds φ (Fin.snoc (Fin.snoc v (mUnpair1 q)) (mUnpair2 q)) :=
    hαiff M _ (emptySetAssignment M)
  simpa only [not_not] using hleft.trans (not_congr ((hβiff M hI0 v q).trans hright))

theorem exists_packedComparisonFormula {n : ℕ}
    (ρ : FOFormula 4) (hρ : ρ.IsPi n) :
    ∃ θ : FOFormula 4, θ.IsSigma (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M)
        (s d x y i : M),
        FOHolds θ ![mPair s d, x, y, i] ↔
          ComparisonFormula.RawColor ρ ![s, d] s x y i := by
  obtain ⟨α, hα, hαiff⟩ := ComparisonFormula.exists_colorFormula.{u} ρ hρ
    (![.var 3, .var 4] : Fin 2 → L2Term 5) (.var 3) (.var 0) (.var 1) (.var 2)
  obtain ⟨β, hβ, hβiff⟩ := exists_uniform_isSigma_pairFold.{u} (p := 3) α hα
  let σ : Fin 4 → Fin 4 := ![1, 2, 3, 0]
  refine ⟨β.renameVars σ, hβ.renameVars σ, fun M _ hI s d x y i ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hv : ![mPair s d, x, y, i] ∘ σ = Fin.snoc ![x, y, i] (mPair s d) := by
    ext j
    fin_cases j <;> rfl
  have hw : Fin.snoc (Fin.snoc ![x, y, i] s) d = ![x, y, i, s, d] := by
    ext j
    fin_cases j <;> rfl
  change (β.renameVars σ).Holds _ (emptySetAssignment M) ↔ _
  rw [L2Formula.holds_renameVars, hv]
  change FOHolds β (Fin.snoc ![x, y, i] (mPair s d)) ↔ _
  rw [hβiff M hI0, mUnpair1_mPair hI0, mUnpair2_mPair hI0, hw]
  have hparams : (fun j : Fin 2 ↦
      ((![.var 3, .var 4] : Fin 2 → L2Term 5) j).eval ![x, y, i, s, d]) = ![s, d] := by
    ext j
    fin_cases j <;> rfl
  simpa [hparams, L2Term.eval_var] using hαiff M hI ![x, y, i, s, d]

noncomputable def packedComparisonFormula {n : ℕ}
    (ρ : FOFormula 4) (hρ : ρ.IsPi n) : FOFormula 4 :=
  Classical.choose (exists_packedComparisonFormula.{u} ρ hρ)

theorem packedComparisonFormula_isSigma {n : ℕ}
    (ρ : FOFormula 4) (hρ : ρ.IsPi n) :
    (packedComparisonFormula.{u} ρ hρ).IsSigma (n + 1) :=
  (Classical.choose_spec (exists_packedComparisonFormula.{u} ρ hρ)).1

theorem packedComparisonFormula_iff {n : ℕ}
    (ρ : FOFormula 4) (hρ : ρ.IsPi n)
    (M : Type u) [ExpArith M] (hI : ModelsFirstOrderISigma n M)
    (s d x y i : M) :
    FOHolds (packedComparisonFormula.{u} ρ hρ) ![mPair s d, x, y, i] ↔
      ComparisonFormula.RawColor ρ ![s, d] s x y i :=
  (Classical.choose_spec (exists_packedComparisonFormula.{u} ρ hρ)).2 M hI s d x y i

end Pigeonhole_Principle
