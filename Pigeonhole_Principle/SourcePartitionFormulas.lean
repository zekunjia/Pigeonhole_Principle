module

public import Pigeonhole_Principle.SourcePartitionPredicates
public import Pigeonhole_Principle.UniformPairFormulas
public import Pigeonhole_Principle.TableSupportFormulas

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

universe u

private def guard : FOFormula 7 :=
  .and (.lt (.var 2) (.var 3))
    (.and (.lt (.var 3) (.var 0))
      (.and (.lt (.var 4) (.exp2 (.var 0)))
        (.and (.lt (.var 5) (.var 1))
          (.not ((bitMEqFormula (.var 4) (.var 2) .one).iff
            (bitMEqFormula (.var 4) (.var 3) .one))))))

private theorem guard_bounded : guard.IsSigma0 :=
  .and (.lt _ _) (.and (.lt _ _) (.and (.lt _ _)
    (.and (.lt _ _) ((isSigma0_bitMEqFormula _ _ _).iff
      (isSigma0_bitMEqFormula _ _ _)).not)))

theorem exists_formula {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n) :
    ∃ ρ : FOFormula 4, ρ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (s d x z : M),
        FOHolds ρ ![s, d, x, z] ↔ RawWitness γ s d x z := by
  let σ : Fin 4 → Fin 7 := ![1, 4, 5, 6]
  obtain ⟨η, hη, hηiff⟩ := exists_isPi_and_sigma0.{u}
    (hγ.renameVars σ) guard guard_bounded
  obtain ⟨ξ, hξ, hξiff⟩ := exists_uniform_isPi_pairFold.{u} (p := 5) η hη
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_isPi_pairFold.{u} (p := 4) ξ hξ
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_isPi_pairArgument.{u} (p := 2) χ hχ
  refine ⟨ρ, hρ, fun M _ hI0 s d x z ↦ ?_⟩
  have h₁ := hρiff M hI0 ![s, d] x z
  have h₂ := hχiff M hI0 ![s, d, mUnpair1 x, mUnpair2 x] z
  have h₃ := hξiff M hI0 ![s, d, mUnpair1 x, mUnpair2 x, mUnpair1 z]
    (mUnpair2 z)
  simp only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  have hv : (![s, d, mUnpair1 x, mUnpair2 x, mUnpair1 z,
      mUnpair1 (mUnpair2 z), mUnpair2 (mUnpair2 z)] : Fin 7 → M) ∘ σ =
      ![d, mUnpair1 z, mUnpair1 (mUnpair2 z), mUnpair2 (mUnpair2 z)] := by
    ext i
    fin_cases i <;> rfl
  have hbit :
      ¬ (bitM (mUnpair1 z) (mUnpair1 x) = 1 ↔
        bitM (mUnpair1 z) (mUnpair2 x) = 1) ↔
      bitM (mUnpair1 z) (mUnpair1 x) ≠ bitM (mUnpair1 z) (mUnpair2 x) := by
    rcases bitM_eq_zero_or_one hI0 (mUnpair1 z) (mUnpair1 x) with h | h <;>
      rcases bitM_eq_zero_or_one hI0 (mUnpair1 z) (mUnpair2 x) with h' | h' <;>
      simp [h, h']
  change η.Holds _ (emptySetAssignment M) ↔ _
  rw [hηiff M, L2Formula.holds_renameVars, hv]
  simp only [guard, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_not, L2Formula.holds_iff, holds_bitMEqFormula_iff hI0,
    L2Term.eval_var, L2Term.eval_one, L2Term.eval_exp2,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold RawWitness FOHolds
  tauto

noncomputable def formula {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n) : FOFormula 4 :=
  Classical.choose (exists_formula.{u} γ hγ)

theorem formula_isPi {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n) :
    (formula.{u} γ hγ).IsPi n := (Classical.choose_spec (exists_formula.{u} γ hγ)).1

theorem formula_iff {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅) (s d x z : M) :
    FOHolds (formula.{u} γ hγ) ![s, d, x, z] ↔ RawWitness γ s d x z :=
  (Classical.choose_spec (exists_formula.{u} γ hγ)).2 M hI0 s d x z

end Pigeonhole_Principle.SourcePartition
