module

public import Pigeonhole_Principle.UniformWitnessMatrix
public import Pigeonhole_Principle.UnpairDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_uniform_isPi_pairFold {n p : ℕ}
    (φ : FOFormula (p + 2)) (hφ : φ.IsPi n) :
    ∃ ψ : FOFormula (p + 1), ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (q : M),
        FOHolds ψ (Fin.snoc v q) ↔
          FOHolds φ (Fin.snoc (Fin.snoc v (mUnpair1 q)) (mUnpair2 q)) := by
  let σ : Fin (p + 2) → Fin (p + 3) :=
    Fin.snoc (Fin.snoc (fun j ↦ j.castSucc.castSucc.castSucc)
      (Fin.last (p + 1)).castSucc) (Fin.last (p + 2))
  let guard : FOFormula (p + 3) :=
    mPairEqFormula (.var (Fin.last (p + 1)).castSucc)
      (.var (Fin.last (p + 2))) (.var (Fin.last p).castSucc.castSucc)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_imp_sigma0.{u}
    (hφ.renameVars σ) guard (isSigma0_mPairEqFormula _ _ _)
  obtain ⟨η, hη, hηiff⟩ := exists_uniform_isPi_boundedAll_le.{u}
    (.var (Fin.last p).castSucc) hχ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_boundedAll_le.{u}
    (.var (Fin.last p)) hη
  refine ⟨ψ, hψ, fun M _ hI0 v q ↦ ?_⟩
  have hvec (x y : M) : Fin.snoc (Fin.snoc (Fin.snoc v q) x) y ∘ σ =
      Fin.snoc (Fin.snoc v x) y := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [σ]
    | cast j => cases j using Fin.lastCases <;> simp [σ]
  change ψ.Holds _ (emptySetAssignment M) ↔ _
  simp_rw [hψiff M, hηiff M, hχiff M]
  simp only [guard, holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars,
    L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, hvec]
  constructor
  · intro h
    exact h _ (mUnpair1_le hI0 q) _ (mUnpair2_le hI0 q) (mPair_mUnpair hI0 q)
  · intro h x _hx y _hy hxy
    have hx : mUnpair1 q = x := by rw [← hxy, mUnpair1_mPair hI0]
    have hy : mUnpair2 q = y := by rw [← hxy, mUnpair2_mPair hI0]
    simpa only [hx, hy] using h

theorem exists_uniform_isPi_pairArgument {n p : ℕ}
    (φ : FOFormula (p + 3)) (hφ : φ.IsPi n) :
    ∃ ψ : FOFormula (p + 2), ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin p → M) (q z : M),
        FOHolds ψ (Fin.snoc (Fin.snoc v q) z) ↔
          FOHolds φ (Fin.snoc (Fin.snoc (Fin.snoc v
            (mUnpair1 q)) (mUnpair2 q)) z) := by
  let σ : Fin (p + 3) → Fin (p + 3) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun j ↦ j.castSucc.castSucc.castSucc)
      (Fin.last (p + 1)).castSucc) (Fin.last (p + 2)))
      (Fin.last p).castSucc.castSucc
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_isPi_pairFold.{u}
    (φ.renameVars σ) (hφ.renameVars σ)
  let τ : Fin (p + 2) → Fin (p + 2) :=
    Fin.snoc (Fin.snoc (fun j ↦ j.castSucc.castSucc)
      (Fin.last (p + 1))) (Fin.last p).castSucc
  refine ⟨χ.renameVars τ, hχ.renameVars τ, fun M _ hI0 v q z ↦ ?_⟩
  have hvτ : Fin.snoc (Fin.snoc v q) z ∘ τ = Fin.snoc (Fin.snoc v z) q := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [τ]
    | cast j => cases j using Fin.lastCases <;> simp [τ]
  have hvσ : Fin.snoc (Fin.snoc (Fin.snoc v z) (mUnpair1 q)) (mUnpair2 q) ∘ σ =
      Fin.snoc (Fin.snoc (Fin.snoc v (mUnpair1 q)) (mUnpair2 q)) z := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [σ]
    | cast j => cases j using Fin.lastCases with
      | last => simp [σ]
      | cast j => cases j using Fin.lastCases <;> simp [σ]
  change (χ.renameVars τ).Holds _ (emptySetAssignment M) ↔ _
  rw [L2Formula.holds_renameVars, hvτ]
  change FOHolds χ (Fin.snoc (Fin.snoc v z) q) ↔ _
  rw [hχiff M hI0]
  change (φ.renameVars σ).Holds _ (emptySetAssignment M) ↔ _
  rw [L2Formula.holds_renameVars, hvσ]

end Pigeonhole_Principle
