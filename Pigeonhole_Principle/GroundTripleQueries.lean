module

public import Pigeonhole_Principle.UniformTripleFormulas

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

noncomputable def parameterA (p : M) : M := mUnpair1 p
noncomputable def parameterE (p : M) : M := mUnpair2 p
noncomputable def parameterC (p : M) : M := mUnpair1 (parameterA p)
noncomputable def parameterE0 (p : M) : M := mUnpair2 (parameterA p)

def IncreasingRow (c E σ : M) : Prop :=
  ∀ j < c, rowAt σ j < E ∧ ∀ i < j, rowAt σ i < rowAt σ j

noncomputable def rowTriple (σ τ : M) : M :=
  tripleCode (rowAt σ (tripleFirst τ)) (rowAt σ (tripleSecond τ))
    (rowAt σ (tripleThird τ))

def TripleQuery (p s : M) : Prop :=
  mUnpair1 s = 0 ∧ TripleBelow (parameterE p) (mUnpair2 s)

def SequenceQuery (p s : M) : Prop :=
  mUnpair1 s = 1 ∧ IncreasingRow (parameterC p) (parameterE p) (mUnpair2 s)

def SequenceTriple (c σ τ : M) : Prop :=
  ∃ j < tripleIndexBound c, TripleBelow c j ∧ rowTriple σ j = τ

theorem IncreasingRow.rowTriple_below (hI0 : ModelsISigma 0 M ∅)
    {c E σ j : M} (hσ : IncreasingRow c E σ) (hj : TripleBelow c j) :
    TripleBelow E (rowTriple σ j) := by
  have h2 := hσ (tripleThird j) hj.2.2
  have h1 := hσ (tripleSecond j) (hj.2.1.trans hj.2.2)
  have h01 := h1.2 (tripleFirst j) hj.1
  have h12 := h2.2 (tripleSecond j) hj.2.1
  simpa only [rowTriple, TripleBelow, tripleFirst_code hI0, tripleSecond_code hI0,
    tripleThird_code hI0] using (show
      rowAt σ (tripleFirst j) < rowAt σ (tripleSecond j) ∧
      rowAt σ (tripleSecond j) < rowAt σ (tripleThird j) ∧
      rowAt σ (tripleThird j) < E from ⟨h01, h12, h2.1⟩)

namespace Syntax

noncomputable def rowTriple {r : ℕ} (S T : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r :=
  .tripleCode (.rowAt S T.unpairLeft) (.rowAt S T.unpairRight.unpairLeft)
    (.rowAt S T.unpairRight.unpairRight)

noncomputable def increasingBody : UniformBoundedPredicate.{u} 4 :=
  (UniformBoundedPredicate.lt (.rowAt (.var 2) (.var 3)) (.var 1)).and
    ((UniformBoundedPredicate.lt (.rowAt (.var 2) (.var 4))
      (.rowAt (.var 2) (.var 3))).allBound (.var 3))

noncomputable def increasingRow : UniformBoundedPredicate.{u} 3 :=
  increasingBody.allBound (.var 0)

noncomputable def tripleQuery : UniformBoundedPredicate.{u} 2 :=
  (UniformBoundedPredicate.eq (UniformBoundedFunction.unpairLeft (.var 1)) (.const 0)).and
    (PairProductSyntax.tripleBelow.comp
      ![(UniformBoundedFunction.var 0).unpairRight, (UniformBoundedFunction.var 1).unpairRight])

noncomputable def sequenceQuery : UniformBoundedPredicate.{u} 2 :=
  (UniformBoundedPredicate.eq (UniformBoundedFunction.unpairLeft (.var 1)) (.const 1)).and
    (increasingRow.comp ![(UniformBoundedFunction.var 0).unpairLeft.unpairLeft,
      (UniformBoundedFunction.var 0).unpairRight, (UniformBoundedFunction.var 1).unpairRight])

noncomputable def sequenceTriple : UniformBoundedPredicate.{u} 3 :=
  ((PairProductSyntax.tripleBelow.comp ![.var 0, .var 3]).and
    (UniformBoundedPredicate.eq (rowTriple (.var 1) (.var 3)) (.var 2))).exBound
      (.tripleBound (.var 0))

@[simp] theorem eval_rowTriple {r : ℕ} (S T : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (rowTriple S T).eval v = GroundTriples.rowTriple (S.eval v) (T.eval v) := rfl

@[simp] theorem eval_increasingRow (v : Fin 3 → M) :
    increasingRow.{u}.eval v ↔ IncreasingRow (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [increasingRow, increasingBody, IncreasingRow]

@[simp] theorem eval_tripleQuery (v : Fin 2 → M) :
    tripleQuery.{u}.eval v ↔ TripleQuery (v 0) (v 1) := by
  simp [tripleQuery, TripleQuery, parameterE, PairProductSyntax.tripleBelow,
    TripleBelow, tripleFirst, tripleSecond, tripleThird]

@[simp] theorem eval_sequenceQuery (v : Fin 2 → M) :
    sequenceQuery.{u}.eval v ↔ SequenceQuery (v 0) (v 1) := by
  simp [sequenceQuery, SequenceQuery, parameterC, parameterE, parameterA]

@[simp] theorem eval_sequenceTriple (v : Fin 3 → M) :
    sequenceTriple.{u}.eval v ↔ SequenceTriple (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [sequenceTriple, SequenceTriple, PairProductSyntax.tripleBelow,
    TripleBelow, tripleFirst, tripleSecond, tripleThird]

end Syntax

end Pigeonhole_Principle.GroundTriples
