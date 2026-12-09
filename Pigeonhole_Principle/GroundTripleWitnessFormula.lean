module

public import Pigeonhole_Principle.GroundTripleQueries
public import Pigeonhole_Principle.UniformPiPredicateConjunctions

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

def TripleAnswer (κ : FOFormula 4) (w s p : M) : Prop :=
  FOHolds κ ![mUnpair2 w, mUnpair2 s, mUnpair1 w, p] ∧ mUnpair1 w < 2

def SequenceAnswer (κ : FOFormula 4) (w s p : M) : Prop :=
  (FOHolds κ ![mUnpair1 (mUnpair2 w), rowTriple (mUnpair2 s) (mUnpair1 w), 0, p] ∧
    FOHolds κ ![mUnpair2 (mUnpair2 (mUnpair2 w)),
      rowTriple (mUnpair2 s) (mUnpair1 (mUnpair2 (mUnpair2 w))), 1, p]) ∧
  (TripleBelow (parameterC p) (mUnpair1 w) ∧
    TripleBelow (parameterC p) (mUnpair1 (mUnpair2 (mUnpair2 w))))

def QueryWitness (κ : FOFormula 4) (w s p : M) : Prop :=
  (TripleQuery p s → TripleAnswer κ w s p) ∧
    (SequenceQuery p s → SequenceAnswer κ w s p)

namespace Syntax

noncomputable def queryWitness {n : ℕ} (κ : FOFormula 4) (hκ : κ.IsPi n) :
    UniformPiPredicate.{u} n 3 :=
  let W : UniformBoundedFunction.{u} 3 := .var 0
  let S : UniformBoundedFunction.{u} 3 := .var 1
  let P : UniformBoundedFunction.{u} 3 := .var 2
  let C := P.unpairLeft.unpairLeft
  let K : UniformPiPredicate.{u} n 4 := .of_formula κ hκ
  let A0 := (K.comp ![W.unpairRight, S.unpairRight, W.unpairLeft, P]).andBounded
    (UniformBoundedPredicate.lt W.unpairLeft (.const 2))
  let T0 := rowTriple S.unpairRight W.unpairLeft
  let T1 := rowTriple S.unpairRight W.unpairRight.unpairRight.unpairLeft
  let A1 := ((K.comp ![W.unpairRight.unpairLeft, T0, .const 0, P]).and
    (K.comp ![W.unpairRight.unpairRight.unpairRight, T1, .const 1, P])).andBounded
      ((PairProductSyntax.tripleBelow.comp ![C, W.unpairLeft]).and
        (PairProductSyntax.tripleBelow.comp ![C, W.unpairRight.unpairRight.unpairLeft]))
  (A0.guarded (tripleQuery.comp ![P, S])).and
    (A1.guarded (sequenceQuery.comp ![P, S]))

@[simp] theorem eval_queryWitness {n : ℕ} (κ : FOFormula 4) (hκ : κ.IsPi n)
    (v : Fin 3 → M) :
    (queryWitness.{u} κ hκ).eval v ↔ QueryWitness κ (v 0) (v 1) (v 2) := by
  simp [queryWitness, QueryWitness, TripleAnswer, SequenceAnswer, parameterC, parameterA,
    PairProductSyntax.tripleBelow, TripleBelow, tripleFirst, tripleSecond, tripleThird, Matrix.cons_fin_one]

end Syntax

noncomputable def queryWitnessFormula {n : ℕ} (κ : FOFormula 4) (hκ : κ.IsPi n) :
    FOFormula 3 := (Syntax.queryWitness.{u} κ hκ).formula

theorem queryWitnessFormula_isPi {n : ℕ} (κ : FOFormula 4) (hκ : κ.IsPi n) :
    (queryWitnessFormula.{u} κ hκ).IsPi n := (Syntax.queryWitness κ hκ).isPi

theorem queryWitnessFormula_iff {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    (κ : FOFormula 4) (hκ : κ.IsPi n) (w s p : M) :
    FOHolds (queryWitnessFormula.{u} κ hκ) ![w, s, p] ↔ QueryWitness κ w s p :=
  ((Syntax.queryWitness κ hκ).holds_iff hI _).trans (Syntax.eval_queryWitness κ hκ _)

theorem tripleQuery_not_sequenceQuery {p s : M} (h : TripleQuery p s) :
    ¬ SequenceQuery p s := by
  intro hs
  exact zero_ne_one (h.1.symm.trans hs.1)

theorem exists_queryWitness (hI0 : ModelsISigma 0 M ∅) (κ : FOFormula 4) (s p : M)
    (htr : TripleQuery p s → ∃ i < 2, ∃ z, FOHolds κ ![z, mUnpair2 s, i, p])
    (hsq : SequenceQuery p s → ∃ j₀ j₁,
      TripleBelow (parameterC p) j₀ ∧ TripleBelow (parameterC p) j₁ ∧
      ∃ z₀ z₁, FOHolds κ ![z₀, rowTriple (mUnpair2 s) j₀, 0, p] ∧
        FOHolds κ ![z₁, rowTriple (mUnpair2 s) j₁, 1, p]) :
    ∃ w, QueryWitness κ w s p := by
  by_cases ht : TripleQuery p s
  · obtain ⟨i, hi, z, hz⟩ := htr ht
    refine ⟨mPair i z, ?_, fun hs ↦ (tripleQuery_not_sequenceQuery ht hs).elim⟩
    intro _
    simpa only [TripleAnswer, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hz hi
  · by_cases hs : SequenceQuery p s
    · obtain ⟨j₀, j₁, hj₀, hj₁, z₀, z₁, hz₀, hz₁⟩ := hsq hs
      refine ⟨mPair j₀ (mPair z₀ (mPair j₁ z₁)), fun hh ↦ (ht hh).elim, fun _ ↦ ?_⟩
      simpa only [SequenceAnswer, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
        using And.intro (And.intro hz₀ hz₁) (And.intro hj₀ hj₁)
    · exact ⟨0, fun hh ↦ (ht hh).elim, fun hh ↦ (hs hh).elim⟩

theorem total_queries_give_triple_color (hI0 : ModelsISigma 0 M ∅)
    (κ : FOFormula 4) (p : M) (htotal : ∀ s, ∃ w, QueryWitness κ w s p)
    {τ : M} (hτ : TripleBelow (parameterE p) τ) :
    ∃ i < 2, ∃ z, FOHolds κ ![z, τ, i, p] := by
  obtain ⟨w, hw⟩ := htotal (mPair 0 τ)
  have hq : TripleQuery p (mPair 0 τ) := by
    simpa only [TripleQuery, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro (rfl : (0 : M) = 0) hτ
  obtain ⟨hz, hi⟩ := hw.1 hq
  exact ⟨mUnpair1 w, hi, mUnpair2 w, by simpa only [mUnpair2_mPair hI0] using hz⟩

theorem total_queries_give_two_colors (hI0 : ModelsISigma 0 M ∅)
    (κ : FOFormula 4) (p : M) (htotal : ∀ s, ∃ w, QueryWitness κ w s p)
    {σ : M} (hσ : IncreasingRow (parameterC p) (parameterE p) σ) :
    ∃ j₀ j₁, TripleBelow (parameterC p) j₀ ∧ TripleBelow (parameterC p) j₁ ∧
      (∃ z, FOHolds κ ![z, rowTriple σ j₀, 0, p]) ∧
      (∃ z, FOHolds κ ![z, rowTriple σ j₁, 1, p]) := by
  obtain ⟨w, hw⟩ := htotal (mPair 1 σ)
  have hq : SequenceQuery p (mPair 1 σ) := by
    simpa only [SequenceQuery, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro (rfl : (1 : M) = 1) hσ
  obtain ⟨⟨hz₀, hz₁⟩, hj₀, hj₁⟩ := hw.2 hq
  refine ⟨mUnpair1 w, mUnpair1 (mUnpair2 (mUnpair2 w)), hj₀, hj₁,
    ⟨mUnpair1 (mUnpair2 w), ?_⟩, ⟨mUnpair2 (mUnpair2 (mUnpair2 w)), ?_⟩⟩
  · simpa only [mUnpair2_mPair hI0] using hz₀
  · simpa only [mUnpair2_mPair hI0] using hz₁

end Pigeonhole_Principle.GroundTriples
