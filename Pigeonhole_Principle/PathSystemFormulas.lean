module

public import Pigeonhole_Principle.UniformPairFormulas
public import Pigeonhole_Principle.SourcePartitionSystems

@[expose] public section

namespace Pigeonhole_Principle.PathSystem

open ExpArith

universe u

def RawRel {M : Type*} [ExpArith M] (R : M → M → Prop) (g q z : M) : Prop :=
  mUnpair1 q < mUnpair2 q ∧ mUnpair2 q < g + 1 ∧
    mUnpair1 q ≤ mUnpair1 z ∧ mUnpair1 z < mUnpair2 q ∧
      R (mUnpair1 z) (mUnpair2 z)

private def guard (p : ℕ) : FOFormula (p + 5) :=
  let g : L2Term (p + 5) := .var (Fin.last p).castSucc.castSucc.castSucc.castSucc
  let a : L2Term (p + 5) := .var (Fin.last (p + 1)).castSucc.castSucc.castSucc
  let b : L2Term (p + 5) := .var (Fin.last (p + 2)).castSucc.castSucc
  let x : L2Term (p + 5) := .var (Fin.last (p + 3)).castSucc
  .and (.lt a b) (.and (.lt b (.add g .one))
    (.and (.not (.lt x a)) (.lt x b)))

private theorem guard_bounded (p : ℕ) : (guard p).IsSigma0 :=
  .and (.lt _ _) (.and (.lt _ _) (.and (.not (.lt _ _)) (.lt _ _)))

theorem exists_formula {n p : ℕ} (φ : FOFormula (p + 2)) (hφ : φ.IsPi n) :
    ∃ ρ : FOFormula (p + 3), ρ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (a : Fin p → M) (g q z : M),
        FOHolds ρ (Fin.snoc (Fin.snoc (Fin.snoc a g) q) z) ↔
          RawRel (fun x w ↦ FOHolds φ (Fin.snoc (Fin.snoc a x) w)) g q z := by
  let σ : Fin (p + 2) → Fin (p + 5) :=
    Fin.snoc (Fin.snoc (fun j ↦ j.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 3)).castSucc) (Fin.last (p + 4))
  obtain ⟨η, hη, hηiff⟩ := exists_isPi_and_sigma0.{u}
    (hφ.renameVars σ) (guard p) (guard_bounded p)
  obtain ⟨ξ, hξ, hξiff⟩ := exists_uniform_isPi_pairFold.{u} (p := p + 3) η hη
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_isPi_pairArgument.{u} (p := p + 1) ξ hξ
  refine ⟨ρ, hρ, fun M _ hI0 a g q z ↦ ?_⟩
  rw [hρiff M hI0, hξiff M hI0]
  have hv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a g)
      (mUnpair1 q)) (mUnpair2 q)) (mUnpair1 z)) (mUnpair2 z) ∘ σ =
      Fin.snoc (Fin.snoc a (mUnpair1 z)) (mUnpair2 z) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [σ]
    | cast j => cases j using Fin.lastCases <;> simp [σ]
  change η.Holds _ (emptySetAssignment M) ↔ _
  rw [hηiff M, L2Formula.holds_renameVars, hv]
  simp only [guard, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_not, L2Term.eval_var, L2Term.eval_add, L2Term.eval_one,
    Fin.snoc_last, Fin.snoc_castSucc, not_lt, RawRel, FOHolds]
  tauto

noncomputable def formula {n p : ℕ} (φ : FOFormula (p + 2))
    (hφ : φ.IsPi n) : FOFormula (p + 3) :=
  Classical.choose (exists_formula.{u} φ hφ)

theorem formula_isPi {n p : ℕ} (φ : FOFormula (p + 2)) (hφ : φ.IsPi n) :
    (formula.{u} φ hφ).IsPi n := (Classical.choose_spec (exists_formula.{u} φ hφ)).1

theorem formula_iff {n p : ℕ} (φ : FOFormula (p + 2)) (hφ : φ.IsPi n)
    {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (a : Fin p → M) (g q z : M) :
    FOHolds (formula.{u} φ hφ) (Fin.snoc (Fin.snoc (Fin.snoc a g) q) z) ↔
      RawRel (fun x w ↦ FOHolds φ (Fin.snoc (Fin.snoc a x) w)) g q z :=
  (Classical.choose_spec (exists_formula.{u} φ hφ)).2 M hI0 a g q z

end Pigeonhole_Principle.PathSystem
