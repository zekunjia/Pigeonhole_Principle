module

public import Pigeonhole_Principle.PathSystemFormulas

@[expose] public section

namespace Pigeonhole_Principle.AllSubsetPartition

open ExpArith

universe u

def RawRel {M : Type*} [ExpArith M] (R : M → M → Prop) (s q z : M) : Prop :=
  mUnpair1 q < mUnpair2 q ∧ mUnpair2 q < s ∧ mUnpair1 z < exp2 s ∧
    R (mUnpair1 z) (mUnpair2 z) ∧
      bitM (mUnpair1 z) (mUnpair1 q) ≠ bitM (mUnpair1 z) (mUnpair2 q)

private def guard (p : ℕ) : FOFormula (p + 5) :=
  let s : L2Term (p + 5) := .var (Fin.last p).castSucc.castSucc.castSucc.castSucc
  let a : L2Term (p + 5) := .var (Fin.last (p + 1)).castSucc.castSucc.castSucc
  let b : L2Term (p + 5) := .var (Fin.last (p + 2)).castSucc.castSucc
  let j : L2Term (p + 5) := .var (Fin.last (p + 3)).castSucc
  .and (.lt a b) (.and (.lt b s) (.and (.lt j (.exp2 s))
    (.not ((bitMEqFormula j a .one).iff (bitMEqFormula j b .one)))))

private theorem guard_bounded (p : ℕ) : (guard p).IsSigma0 :=
  .and (.lt _ _) (.and (.lt _ _) (.and (.lt _ _)
    (((isSigma0_bitMEqFormula _ _ _).iff (isSigma0_bitMEqFormula _ _ _)).not)))

theorem exists_formula {n p : ℕ} (φ : FOFormula (p + 2)) (hφ : φ.IsPi n) :
    ∃ ρ : FOFormula (p + 3), ρ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (a : Fin p → M) (s q z : M),
        FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc a s) q) z) ↔
          RawRel (fun x w ↦ FOHolds φ (Fin.snoc (Fin.snoc a x) w)) s q z := by
  let σ : Fin (p + 2) → Fin (p + 5) :=
    Fin.snoc (Fin.snoc (fun j ↦ j.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 3)).castSucc) (Fin.last (p + 4))
  obtain ⟨η, hη, hηiff⟩ := exists_isPi_and_sigma0.{u}
    (hφ.renameVars σ) (guard p) (guard_bounded p)
  obtain ⟨ξ, hξ, hξiff⟩ := exists_uniform_isPi_pairFold.{u} (p := p + 3) η hη
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_isPi_pairArgument.{u} (p := p + 1) ξ hξ
  refine ⟨ρ, hρ, fun M _ hI0 a s q z ↦ ?_⟩
  rw [hρiff M hI0, hξiff M hI0]
  have hv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a s)
      (mUnpair1 q)) (mUnpair2 q)) (mUnpair1 z)) (mUnpair2 z) ∘ σ =
      Fin.snoc (Fin.snoc a (mUnpair1 z)) (mUnpair2 z) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [σ]
    | cast j => cases j using Fin.lastCases <;> simp [σ]
  have hbit :
      ¬ (bitM (mUnpair1 z) (mUnpair1 q) = 1 ↔
        bitM (mUnpair1 z) (mUnpair2 q) = 1) ↔
      bitM (mUnpair1 z) (mUnpair1 q) ≠ bitM (mUnpair1 z) (mUnpair2 q) := by
    rcases bitM_eq_zero_or_one hI0 (mUnpair1 z) (mUnpair1 q) with h | h <;>
      rcases bitM_eq_zero_or_one hI0 (mUnpair1 z) (mUnpair2 q) with h' | h' <;>
      simp [h, h']
  change η.Holds _ (emptySetAssignment M) ↔ _
  rw [hηiff M, L2Formula.holds_renameVars, hv]
  simp only [guard, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_not, L2Formula.holds_iff, holds_bitMEqFormula_iff hI0,
    L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_one,
    Fin.snoc_last, Fin.snoc_castSucc, hbit, RawRel, FOHolds]
  tauto

noncomputable def formula {n p : ℕ} (φ : FOFormula (p + 2))
    (hφ : φ.IsPi n) : FOFormula (p + 3) :=
  Classical.choose (exists_formula.{u} φ hφ)

theorem formula_isPi {n p : ℕ} (φ : FOFormula (p + 2)) (hφ : φ.IsPi n) :
    (formula.{u} φ hφ).IsPi n := (Classical.choose_spec (exists_formula.{u} φ hφ)).1

theorem formula_iff {n p : ℕ} (φ : FOFormula (p + 2)) (hφ : φ.IsPi n)
    {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (a : Fin p → M) (s q z : M) :
    FOHolds (formula.{u} φ hφ) (Fin.snoc (Fin.snoc (Fin.snoc a s) q) z) ↔
      RawRel (fun x w ↦ FOHolds φ (Fin.snoc (Fin.snoc a x) w)) s q z :=
  (Classical.choose_spec (exists_formula.{u} φ hφ)).2 M hI0 a s q z

end Pigeonhole_Principle.AllSubsetPartition
