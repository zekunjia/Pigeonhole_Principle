module

public import Pigeonhole_Principle.OrdinaryRelativeMatrices

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open OrdinaryArithmetic

universe u

noncomputable def boundGuard {m k q : ℕ} (φ : BoundedSyntax m k)
    (V : Fin m → L2Term q) (B : L2Term q) : L2Formula q k :=
  .bdExLe B (boundedTermGraph.{u} φ.majorant (liftedTerms V) B.lift (.var (Fin.last q)))

theorem boundGuard_isSigma0 {m k q : ℕ} (φ : BoundedSyntax m k)
    (V : Fin m → L2Term q) (B : L2Term q) : (boundGuard.{u} φ V B).IsSigma0 :=
  (boundedTermGraph_isSigma0 _ _ _ _).bdExLe _

theorem boundGuard_isOrdinary {m k q : ℕ} (φ : BoundedSyntax m k)
    (V : Fin m → L2Term q) (B : L2Term q)
    (hV : ∀ i, TermIsOrdinary (V i)) (hB : TermIsOrdinary B) :
    FormulaIsOrdinary (boundGuard.{u} φ V B) :=
  (boundedTermGraph_isOrdinary φ.majorant (liftedTerms V) B.lift (.var (Fin.last q))
    (ordinary_liftedTerms hV) hB.lift trivial).bdExLe hB

theorem boundGuard_sound {M : Type u} [ExpArith M] (hI : ModelsFirstOrderISigma 1 M)
    {m k q : ℕ} (φ : BoundedSyntax m k) (V : Fin m → L2Term q) (B : L2Term q)
    (v : Fin q → M) (S : Fin k → Set M) (h : (boundGuard.{u} φ V B).Holds v S) :
    φ.Within (fun i ↦ (V i).eval v) (B.eval v) := by
  obtain ⟨b, hb, hg⟩ := (L2Formula.holds_bdExLe _ _ _ _).mp h
  have he := boundedTermGraph_sound hI φ.majorant _ _ _ _ S hg
  simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last] at he
  exact φ.within_of_majorant_le _ (he ▸ hb)

def parameterTerms (m : ℕ) : Fin m → L2Term (m + 1) := fun i ↦ .var i.castSucc

theorem eval_parameterTerms {M : Type*} [ExpArith M] {m : ℕ} (v : Fin m → M) (B : M) :
    (fun i ↦ (parameterTerms m i).eval (Fin.snoc v B)) = v := by
  funext i
  simp only [parameterTerms, L2Term.eval_var, Fin.snoc_castSucc]

theorem exists_boundGuard {M : Type u} [ExpArith M] (hI : ModelsFirstOrderISigma 1 M)
    {m k : ℕ} (φ : BoundedSyntax m k) (v : Fin m → M) (S : Fin k → Set M) :
    ∃ B : M, (boundGuard.{u} φ (parameterTerms m) (.var (Fin.last m))).Holds (Fin.snoc v B) S := by
  let B := (termMajorant φ.majorant).eval v
  have hvalues := termValuesBelow_majorant φ.majorant v
  refine ⟨B, (L2Formula.holds_bdExLe _ _ _ _).mpr ?_⟩
  refine ⟨φ.majorant.eval v, ?_, ?_⟩
  · simpa only [L2Term.eval_var, Fin.snoc_last, B] using hvalues.eval_lt.le
  apply boundedTermGraph_complete hI φ.majorant _ _ _ _ S
  · simpa only [liftedTerms, L2Term.eval_lift, parameterTerms, L2Term.eval_var,
      Fin.snoc_castSucc, Fin.snoc_last, B] using hvalues
  · simp only [liftedTerms, L2Term.eval_lift, parameterTerms, L2Term.eval_var,
      Fin.snoc_castSucc, Fin.snoc_last]

noncomputable def boundedSigmaFormula {m k : ℕ} (φ : BoundedSyntax m k) : L2Formula m k :=
  ((boundGuard.{u} φ (parameterTerms m) (.var (Fin.last m))).and
    (boundedFormulaMatrix.{u} φ (parameterTerms m) (.var (Fin.last m)))).ex

noncomputable def boundedPiFormula {m k : ℕ} (φ : BoundedSyntax m k) : L2Formula m k :=
  (L2Formula.imp (boundGuard.{u} φ (parameterTerms m) (.var (Fin.last m)))
    (boundedFormulaMatrix.{u} φ (parameterTerms m) (.var (Fin.last m)))).all

theorem boundedSigmaFormula_sigma1 {m k : ℕ} (φ : BoundedSyntax m k) :
    (boundedSigmaFormula.{u} φ).IsSigma 1 :=
  L2Formula.IsSigma.ex_isSigma0 ((boundGuard_isSigma0 _ _ _).and
    (boundedFormulaMatrix_isSigma0 _ _ _))

theorem boundedPiFormula_pi1 {m k : ℕ} (φ : BoundedSyntax m k) :
    (boundedPiFormula.{u} φ).IsPi 1 :=
  L2Formula.IsPi.all_isSigma0 (.imp (boundGuard_isSigma0 _ _ _)
    (boundedFormulaMatrix_isSigma0 _ _ _))

theorem boundedSigmaFormula_isOrdinary {m k : ℕ} (φ : BoundedSyntax m k) :
    FormulaIsOrdinary (boundedSigmaFormula.{u} φ) :=
  ((boundGuard_isOrdinary φ (parameterTerms m) (.var (Fin.last m)) (fun _ ↦ trivial) trivial).and
    (boundedFormulaMatrix_isOrdinary φ (parameterTerms m) (.var (Fin.last m))
      (fun _ ↦ trivial) trivial)).ex

theorem boundedPiFormula_isOrdinary {m k : ℕ} (φ : BoundedSyntax m k) :
    FormulaIsOrdinary (boundedPiFormula.{u} φ) :=
  ⟨boundGuard_isOrdinary φ (parameterTerms m) (.var (Fin.last m)) (fun _ ↦ trivial) trivial,
    boundedFormulaMatrix_isOrdinary φ (parameterTerms m) (.var (Fin.last m))
      (fun _ ↦ trivial) trivial⟩

theorem boundedSigmaFormula_iff {M : Type u} [ExpArith M] (hI : ModelsFirstOrderISigma 1 M)
    {m k : ℕ} (φ : BoundedSyntax m k) (v : Fin m → M) (S : Fin k → Set M) :
    (boundedSigmaFormula.{u} φ).Holds v S ↔ φ.formula.Holds v S := by
  rw [boundedSigmaFormula, L2Formula.holds_ex]
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨hguard, hmatrix⟩ := (L2Formula.holds_and _ _ _ _).mp h
    have hb := boundGuard_sound hI φ _ _ _ S hguard
    have hh := (boundedFormulaMatrix_iff hI φ _ _ _ S hb).mp hmatrix
    simpa only [eval_parameterTerms] using hh
  · intro h
    obtain ⟨B, hguard⟩ := exists_boundGuard hI φ v S
    refine ⟨B, (L2Formula.holds_and _ _ _ _).mpr ⟨hguard, ?_⟩⟩
    apply (boundedFormulaMatrix_iff hI φ _ _ _ S (boundGuard_sound hI φ _ _ _ S hguard)).mpr
    simpa only [eval_parameterTerms] using h

theorem boundedPiFormula_iff {M : Type u} [ExpArith M] (hI : ModelsFirstOrderISigma 1 M)
    {m k : ℕ} (φ : BoundedSyntax m k) (v : Fin m → M) (S : Fin k → Set M) :
    (boundedPiFormula.{u} φ).Holds v S ↔ φ.formula.Holds v S := by
  change (∀ B : M, (boundGuard.{u} φ (parameterTerms m) (.var (Fin.last m))).Holds (Fin.snoc v B) S →
    (boundedFormulaMatrix.{u} φ (parameterTerms m) (.var (Fin.last m))).Holds (Fin.snoc v B) S) ↔ _
  constructor
  · intro h
    obtain ⟨B, hguard⟩ := exists_boundGuard hI φ v S
    have hh := (boundedFormulaMatrix_iff hI φ _ _ _ S
      (boundGuard_sound hI φ _ _ _ S hguard)).mp (h B hguard)
    simpa only [eval_parameterTerms] using hh
  · intro h B hguard
    apply (boundedFormulaMatrix_iff hI φ _ _ _ S
      (boundGuard_sound hI φ _ _ _ S hguard)).mpr
    simpa only [eval_parameterTerms] using h

def RelativeRepresents {m k : ℕ} (φ ψ : L2Formula m k) : Prop :=
  ∀ {M : Type u} [ExpArith M], ModelsFirstOrderISigma 1 M →
    ∀ (v : Fin m → M) (S : Fin k → Set M), ψ.Holds v S ↔ φ.Holds v S

theorem exists_bounded_ordinary_sigma {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0) :
    ∃ ψ : L2Formula m k, ψ.IsSigma 1 ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ := by
  obtain ⟨s, rfl⟩ := exists_boundedSyntax hφ
  exact ⟨boundedSigmaFormula.{u} s, boundedSigmaFormula_sigma1 s,
    boundedSigmaFormula_isOrdinary s, fun hI v S ↦ boundedSigmaFormula_iff hI s v S⟩

theorem exists_bounded_ordinary_pi {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0) :
    ∃ ψ : L2Formula m k, ψ.IsPi 1 ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ := by
  obtain ⟨s, rfl⟩ := exists_boundedSyntax hφ
  exact ⟨boundedPiFormula.{u} s, boundedPiFormula_pi1 s,
    boundedPiFormula_isOrdinary s, fun hI v S ↦ boundedPiFormula_iff hI s v S⟩

end Pigeonhole_Principle.OrdinaryRelative
