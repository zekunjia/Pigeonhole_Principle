module

public import Pigeonhole_Principle.GroundTripleRunCompatibility
public import Pigeonhole_Principle.CertifiedTableResults
public import Pigeonhole_Principle.TripleColorFormula

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith GroundInjection

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

namespace RunFormula

noncomputable def boundedCheck : UniformBoundedPredicate.{u} 4 :=
  let Z : UniformBoundedFunction.{u} 4 := .var 0
  let P : UniformBoundedFunction.{u} 4 := .var 3
  let χ := Syntax.runColorFunction.comp ![P, Z.unpairLeft, Z.unpairRight.unpairLeft]
  (PairProductSyntax.tripleBelow.comp ![P.unpairRight, .var 1]).and
    ((UniformBoundedPredicate.eq (.seq (.const 2) χ (.var 1))
      ((UniformBoundedFunction.var 2).add (.const 1))).and
        (.lt (.var 2) (.const 2)))

theorem boundedCheck_iff {M : Type u} [ExpArith M] (v : Fin 4 → M) :
    boundedCheck.{u}.eval v ↔ TripleBelow (parameterE (v 3)) (v 1) ∧
      HasColor (runColor (v 3) (mUnpair1 (v 0)) (mUnpair1 (mUnpair2 (v 0)))) (v 1) (v 2) := by
  simp [boundedCheck, HasColor, colorValue, parameterE, Syntax.eval_runColorFunction,
    PairProductSyntax.tripleBelow, TripleBelow, tripleFirst, tripleSecond, tripleThird]

noncomputable def tableArguments : Fin 6 → UniformBoundedFunction.{u} 4 :=
  let Z : UniformBoundedFunction.{u} 4 := .var 0
  let A : UniformBoundedFunction.{u} 4 := (UniformBoundedFunction.var 3).unpairLeft
  let e₀ := A.unpairRight
  ![A, e₀, fullMaskFunction.comp ![e₀], Z.unpairLeft.add (.const 1),
    Z.unpairRight.unpairLeft, Z.unpairRight.unpairRight]

end RunFormula

theorem exists_runColorMatrix {n : ℕ} (hn : 1 ≤ n)
    (C : FOFormula 3) (hC : C.IsPi n) :
    ∃ κ : FOFormula 4, κ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M),
        (∀ z τ i p : M, FOHolds κ ![z, τ, i, p] →
          TripleBelow (parameterE p) τ ∧ ∃ T Q : M,
            RequestTable C (parameterA p) (parameterE0 p) T Q ∧
              HasColor (runColor p T Q) τ i) ∧
        (∀ p T Q τ i : M, RequestTable C (parameterA p) (parameterE0 p) T Q →
          TripleBelow (parameterE p) τ → HasColor (runColor p T Q) τ i →
            ∃ z : M, FOHolds κ ![z, τ, i, p]) ∧
        ∀ p : M, ColorFunctional κ p := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨α, ψ, _hα, hψ, hspec⟩ := exists_uniform_certified_table_formula.{u} (p := 1) C hC
    let P : UniformPiPredicate.{u} (k + 1) 4 :=
      ((UniformPiPredicate.of_formula ψ hψ).comp RunFormula.tableArguments).andBounded
        RunFormula.boundedCheck
    refine ⟨P.formula, P.isPi, fun M _ hI ↦ ?_⟩
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    let A (p : M) : M := fullMaskFunction.{u}.eval ![parameterE0 p]
    have hA (p : M) : ∀ e < parameterE0 p, bitM (A p) e = 1 :=
      (exists_uniformFullMask.{u}.choose_spec hI0 (parameterE0 p)).2
    have hev (z τ i p : M) : FOHolds P.formula ![z, τ, i, p] ↔
        CertifiedTable C α ![parameterA p] (parameterE0 p) (A p)
          (mUnpair1 z + 1) (mUnpair1 (mUnpair2 z)) (mUnpair2 (mUnpair2 z)) ∧
        TripleBelow (parameterE p) τ ∧
          HasColor (runColor p (mUnpair1 z) (mUnpair1 (mUnpair2 z))) τ i := by
      rw [P.holds_iff hI]
      simp only [P, UniformPiPredicate.eval_andBounded, UniformPiPredicate.eval_comp,
        UniformPiPredicate.eval_of_formula, RunFormula.boundedCheck_iff]
      have ht := (hspec M hI ![parameterA p] (parameterE0 p) (A p)
        (mUnpair1 z + 1)).2.1 (mUnpair1 (mUnpair2 z)) (mUnpair2 (mUnpair2 z))
      have he : (fun j ↦ (RunFormula.tableArguments.{u} j).eval ![z, τ, i, p]) =
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![parameterA p]
            (parameterE0 p)) (A p)) (mUnpair1 z + 1)) (mUnpair1 (mUnpair2 z)))
              (mUnpair2 (mUnpair2 z)) := by
        ext j
        fin_cases j <;> simp [RunFormula.tableArguments, parameterE0, parameterA, A]
        congr 1
        ext j
        fin_cases j
        rfl
      rw [he, ht]
      rfl
    have table_exact (p T Q B : M)
        (h : CertifiedTable C α ![parameterA p] (parameterE0 p) (A p) (T + 1) Q B) :
        RequestTable C (parameterA p) (parameterE0 p) T Q := by
      have hh := (hspec M hI ![parameterA p] (parameterE0 p) (A p) (T + 1)).2.2.1 Q B h
      intro e he t ht
      simpa [Candidate] using hh.2 e he (hA p e he) t (lt_add_one_iff.mpr ht)
    have helim (z τ i p : M) (h : FOHolds P.formula ![z, τ, i, p]) :
        TripleBelow (parameterE p) τ ∧ ∃ T Q : M,
          RequestTable C (parameterA p) (parameterE0 p) T Q ∧
            HasColor (runColor p T Q) τ i := by
      obtain ⟨ht, hτ, hi⟩ := (hev z τ i p).mp h
      exact ⟨hτ, _, _, table_exact _ _ _ _ ht, hi⟩
    refine ⟨helim, ?_, ?_⟩
    · intro p T Q τ i hQ hτ hi
      obtain ⟨Q', B, hQB⟩ :=
        (hspec M hI ![parameterA p] (parameterE0 p) (A p) (T + 1)).2.2.2
      have hQ' := table_exact p T Q' B hQB
      have hi' := (runColor_extends_tables hI0 hQ hQ' le_rfl).hasColor (hτ.lt_bound hI0) hi
      refine ⟨mPair T (mPair Q' B), (hev _ τ i p).mpr ?_⟩
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hQB (And.intro hτ hi')
    · intro p τ hτ i _hi j _hj z w hz hw
      obtain ⟨_, T, Q, hQ, hi⟩ := helim z τ i p hz
      obtain ⟨_, T', Q', hQ', hj⟩ := helim w τ j p hw
      exact runColor_unique_color hI0 hQ hQ' hi hj (hτ.lt_bound hI0)

end Pigeonhole_Principle.GroundTriples
