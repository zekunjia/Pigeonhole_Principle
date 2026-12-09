module

public import Pigeonhole_Principle.UniformPairFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

structure UniversalSigmaFormula (n : ℕ) where
  formula : FOFormula 2
  isSigma : formula.IsSigma n
  universal : ∀ (φ : FOFormula 1), φ.IsSigma n →
    ∃ e : ℕ, ∀ x : ℕ, FOHolds formula ![e, x] ↔ FOHolds φ ![x]

structure UniversalPiFormula (n : ℕ) where
  formula : FOFormula 2
  isPi : formula.IsPi n
  universal : ∀ (φ : FOFormula 1), φ.IsPi n →
    ∃ e : ℕ, ∀ x : ℕ, FOHolds formula ![e, x] ↔ FOHolds φ ![x]

theorem UniversalSigmaFormula.exists_pi {n : ℕ} (U : UniversalSigmaFormula n) :
    Nonempty (UniversalPiFormula n) := by
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{0} U.isSigma
  refine ⟨⟨ψ, hψ, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨ν, hν, hνiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{0} hφ
  obtain ⟨e, he⟩ := U.universal ν hν
  refine ⟨e, fun x ↦ ?_⟩
  have hleft : FOHolds ψ ![e, x] ↔ ¬ FOHolds U.formula ![e, x] :=
    hψiff ℕ ![e, x] (emptySetAssignment ℕ)
  have hright : FOHolds ν ![x] ↔ ¬ FOHolds φ ![x] :=
    hνiff ℕ ![x] (emptySetAssignment ℕ)
  simpa only [not_not] using hleft.trans (not_congr ((he x).trans hright))

noncomputable def UniversalSigmaFormula.toPi {n : ℕ} (U : UniversalSigmaFormula n) :
    UniversalPiFormula n :=
  Classical.choice U.exists_pi

theorem UniversalPiFormula.exists_sigma {n : ℕ} (U : UniversalPiFormula n) :
    Nonempty (UniversalSigmaFormula n) := by
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{0} U.isPi
  refine ⟨⟨ψ, hψ, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨ν, hν, hνiff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{0} hφ
  obtain ⟨e, he⟩ := U.universal ν hν
  refine ⟨e, fun x ↦ ?_⟩
  have hleft : FOHolds ψ ![e, x] ↔ ¬ FOHolds U.formula ![e, x] :=
    hψiff ℕ ![e, x] (emptySetAssignment ℕ)
  have hright : FOHolds ν ![x] ↔ ¬ FOHolds φ ![x] :=
    hνiff ℕ ![x] (emptySetAssignment ℕ)
  simpa only [not_not] using hleft.trans (not_congr ((he x).trans hright))

noncomputable def UniversalPiFormula.toSigma {n : ℕ} (U : UniversalPiFormula n) :
    UniversalSigmaFormula n :=
  Classical.choice U.exists_sigma

theorem exists_sigmaSuccessorFormula {n : ℕ}
    (U : FOFormula 2) (hU : U.IsPi n) :
    ∃ ψ : FOFormula 2, ψ.IsSigma (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (e x : M),
        FOHolds ψ ![e, x] ↔ ∃ y : M, FOHolds U ![e, mPair x y] := by
  let atPair : Fin 2 → Fin 4 := ![0, 3]
  let guard : FOFormula 4 := mPairEqFormula (.var 1) (.var 2) (.var 3)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_and_sigma0.{u}
    (hU.renameVars atPair) guard (isSigma0_mPairEqFormula _ _ _)
  refine ⟨χ.ex.ex, (L2Formula.IsSigma.of_isPi hχ).ex.ex, fun M _ hI0 e x ↦ ?_⟩
  have hvec (y q : M) :
      Fin.snoc (Fin.snoc ![e, x] y) q ∘ atPair = ![e, q] := by
    ext i
    fin_cases i <;> rfl
  change χ.ex.ex.Holds _ (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_ex]
  simp_rw [hχiff M]
  simp only [guard, holds_mPairEqFormula_iff hI0,
    L2Formula.holds_renameVars, hvec, L2Term.eval_var]
  change (∃ y q : M, FOHolds U ![e, q] ∧ mPair x y = q) ↔ _
  constructor
  · rintro ⟨y, q, hq, rfl⟩
    exact ⟨y, hq⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, mPair x y, hy, rfl⟩

theorem UniversalPiFormula.exists_sigmaSucc {n : ℕ} (U : UniversalPiFormula n) :
    Nonempty (UniversalSigmaFormula (n + 1)) := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_sigmaSuccessorFormula.{0} U.formula U.isPi
  refine ⟨⟨ψ, hψ, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨α, hα, hαiff⟩ := exists_uniform_single_ex_of_sigma_succ.{0} hφ
  obtain ⟨β, hβ, hβiff⟩ := exists_uniform_isPi_pairFold.{0} (p := 0) α hα
  obtain ⟨e, he⟩ := U.universal β hβ
  have hI0 : ModelsISigma 0 ℕ ∅ := modelsISigma_nat 0 ∅
  have hvec₁ (q : ℕ) :
      Fin.snoc (fun i : Fin 0 ↦ i.elim0) q = ![q] := by
    ext i
    fin_cases i
    rfl
  have hvec₂ (x y : ℕ) : Fin.snoc ![x] y = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  have hpacked (x y : ℕ) : FOHolds β ![mPair x y] ↔ FOHolds α ![x, y] := by
    simpa only [hvec₁, hvec₂, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      hβiff ℕ hI0 (fun i : Fin 0 ↦ i.elim0) (mPair x y)
  refine ⟨e, fun x ↦ ?_⟩
  rw [hψiff ℕ hI0 e x]
  have hmatrix : FOHolds φ ![x] ↔ ∃ y : ℕ, FOHolds α ![x, y] := by
    simpa only [hvec₂] using hαiff ℕ hI0 ![x] (emptySetAssignment ℕ)
  rw [hmatrix]
  exact exists_congr fun y ↦ (he (mPair x y)).trans (hpacked x y)

noncomputable def UniversalPiFormula.sigmaSucc {n : ℕ} (U : UniversalPiFormula n) :
    UniversalSigmaFormula (n + 1) :=
  Classical.choice U.exists_sigmaSucc

noncomputable def universalSigmaFormulaFromBase (base : UniversalSigmaFormula 1) :
    (n : ℕ) → UniversalSigmaFormula (n + 1)
  | 0 => base
  | n + 1 => (universalSigmaFormulaFromBase base n).toPi.sigmaSucc

noncomputable def universalPiFormulaFromBase (base : UniversalSigmaFormula 1)
    (n : ℕ) : UniversalPiFormula (n + 1) :=
  (universalSigmaFormulaFromBase base n).toPi

theorem exists_universalPiFormula_of_base (base : UniversalSigmaFormula 1)
    (n : ℕ) (hn : 0 < n) : Nonempty (UniversalPiFormula n) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n => exact ⟨universalPiFormulaFromBase base n⟩

theorem exists_universalSigmaFormula_of_base (base : UniversalSigmaFormula 1)
    (n : ℕ) (hn : 0 < n) : Nonempty (UniversalSigmaFormula n) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n => exact ⟨universalSigmaFormulaFromBase base n⟩

end Pigeonhole_Principle
