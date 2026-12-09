module

public import Pigeonhole_Principle.GroundInjectionDefinitions
public import Pigeonhole_Principle.UniformPairFormulas
public import Pigeonhole_Principle.UniformBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle.GroundInjection

open ExpArith

universe u

theorem exists_candidateFormula {n : ℕ}
    (θ : FOFormula 3) (hθ : θ.IsSigma (n + 1)) :
    ∃ χ : FOFormula 3, χ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (d x : M),
        (∀ q, Candidate χ d x q → mUnpair1 q < d ∧ Eval θ d (mUnpair1 q) x) ∧
        ((∃ q, Candidate χ d x q) ↔ ∃ e < d, Eval θ d e x) := by
  obtain ⟨ξ, hξ, hξiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hθ
  let bound : FOFormula 4 := .lt (.var 1) (.var 0)
  obtain ⟨η, hη, hηiff⟩ := exists_isPi_and_sigma0.{u} hξ bound (.lt _ _)
  let swap : Fin 4 → Fin 4 := ![0, 2, 1, 3]
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_isPi_pairFold.{u}
    (p := 2) (η.renameVars swap) (hη.renameVars swap)
  refine ⟨χ, hχ, fun M _ hI0 d x ↦ ?_⟩
  have hvec₁ (q : M) : Fin.snoc ![d, x] q = ![d, x, q] := by
    ext i
    fin_cases i <;> rfl
  have hvec₂ (q : M) :
      Fin.snoc (Fin.snoc ![d, x] (mUnpair1 q)) (mUnpair2 q) ∘ swap =
        ![d, mUnpair1 q, x, mUnpair2 q] := by
    ext i
    fin_cases i <;> rfl
  have hvec₃ (e w : M) : Fin.snoc ![d, e, x] w = ![d, e, x, w] := by
    ext i
    fin_cases i <;> rfl
  have hC (q : M) : Candidate χ d x q ↔
      FOHolds ξ ![d, mUnpair1 q, x, mUnpair2 q] ∧ mUnpair1 q < d := by
    unfold Candidate
    rw [← hvec₁, hχiff M hI0]
    change (η.renameVars swap).Holds _ (emptySetAssignment M) ↔ _
    rw [L2Formula.holds_renameVars, hvec₂, hηiff M]
    simp only [bound, L2Formula.holds_lt, L2Term.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hE (e : M) : Eval θ d e x ↔ ∃ w : M, FOHolds ξ ![d, e, x, w] := by
    unfold Eval FOHolds
    rw [hξiff M hI0]
    simp only [hvec₃]
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · obtain ⟨hξq, hqd⟩ := (hC q).mp hq
    exact ⟨hqd, (hE (mUnpair1 q)).mpr ⟨mUnpair2 q, hξq⟩⟩
  · constructor
    · rintro ⟨q, hq⟩
      obtain ⟨hξq, hqd⟩ := (hC q).mp hq
      exact ⟨mUnpair1 q, hqd, (hE _).mpr ⟨mUnpair2 q, hξq⟩⟩
    · rintro ⟨e, hed, he⟩
      obtain ⟨w, hw⟩ := (hE e).mp he
      refine ⟨mPair e w, (hC _).mpr ?_⟩
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hw hed

theorem exists_leastCodeGraphFormula {n : ℕ}
    (χ : FOFormula 3) (hχ : χ.IsPi n) :
    ∃ ψ : FOFormula 3, ψ.IsSigma (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M) (d x y : M),
        FOHolds ψ ![d, x, y] ↔ LeastCodeGraph χ d x y := by
  let atCode : Fin 3 → Fin 4 := ![0, 1, 3]
  let atEarlier : Fin 3 → Fin 5 := ![0, 1, 4]
  obtain ⟨ν, hν, hνiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u}
    (hχ.renameVars atEarlier)
  obtain ⟨η, hη, hηiff⟩ := exists_uniform_isSigma_boundedAll_lt.{u}
    (.var 3) hν
  obtain ⟨δ, hδ, hδiff⟩ := exists_isSigma_and.{u}
    (L2Formula.IsSigma.of_isPi (hχ.renameVars atCode))
    (isSigma_mono (Nat.le_succ n) hη)
  let pairGuard : FOFormula 5 := mPairEqFormula (.var 2) (.var 4) (.var 3)
  obtain ⟨ε, hε, hεiff⟩ := exists_isSigma_and_sigma0.{u} hδ.liftVar
    pairGuard (isSigma0_mPairEqFormula _ _ _)
  refine ⟨ε.ex.ex, hε.ex.ex, fun M _ hI d x y ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hvec₁ (q : M) :
      Fin.snoc ![d, x, y] q ∘ atCode = ![d, x, q] := by
    ext i
    fin_cases i <;> rfl
  have hvec₂ (q r : M) :
      Fin.snoc (Fin.snoc ![d, x, y] q) r ∘ atEarlier = ![d, x, r] := by
    ext i
    fin_cases i <;> rfl
  change ε.ex.ex.Holds _ (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_ex]
  simp_rw [hεiff M, L2Formula.holds_liftVar, hδiff M]
  simp_rw [hηiff M hI, hνiff M]
  simp only [pairGuard, holds_mPairEqFormula_iff hI0,
    L2Formula.holds_renameVars, hvec₁, hvec₂, L2Term.eval_var]
  change (∃ q w : M,
    (Candidate χ d x q ∧ ∀ r < q, ¬ Candidate χ d x r) ∧ mPair y w = q) ↔ _
  constructor
  · rintro ⟨q, w, hq, hp⟩
    refine ⟨q, hq, ?_⟩
    rw [← hp, mUnpair1_mPair hI0]
  · rintro ⟨q, hq, hqy⟩
    refine ⟨q, mUnpair2 q, hq, ?_⟩
    rw [← hqy, mPair_mUnpair hI0]

theorem exists_leastCodeMatrix {n : ℕ}
    (χ : FOFormula 3) (hχ : χ.IsPi n) :
    ∃ γ : FOFormula 4, γ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M) (d x y : M),
        (∃ w : M, FOHolds γ ![d, x, y, w]) ↔ LeastCodeGraph χ d x y := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_leastCodeGraphFormula.{u} χ hχ
  obtain ⟨γ, hγ, hγiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hψ
  refine ⟨γ, hγ, fun M _ hI d x y ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hvec (w : M) : Fin.snoc ![d, x, y] w = ![d, x, y, w] := by
    ext i
    fin_cases i <;> rfl
  have hnorm := hγiff M hI0 ![d, x, y] (emptySetAssignment M)
  simp only [hvec] at hnorm
  exact hnorm.symm.trans (hψiff M hI d x y)

end Pigeonhole_Principle.GroundInjection
