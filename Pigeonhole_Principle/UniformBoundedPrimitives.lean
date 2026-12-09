module

public import Pigeonhole_Principle.UniformBoundedFunctions

@[expose] public section

namespace Pigeonhole_Principle.UniformBoundedFunction

open ExpArith

universe u

noncomputable def pairBase : UniformBoundedFunction.{u} 2 where
  eval := fun v ↦ mPair (v 0) (v 1)
  graph := mPairEqFormula (.var 0) (.var 1) (.var 2)
  graph_delta0 := isSigma0_mPairEqFormula _ _ _
  bound :=
    let b : L2Term 2 := .add (.var 0) (.var 1)
    .add (.add (.mul (.add b b) (.add (.add b b) .one)) b) .one
  graph_iff := by
    intro M _ hI0 v y
    simp only [FOHolds, holds_mPairEqFormula_iff hI0, L2Term.eval_var]
    rfl
  lt_bound := by
    intro M _ hI0 v
    exact mPair_lt_pairIndexBound hI0 le_self_add le_add_self

noncomputable def unpairLeftBase : UniformBoundedFunction.{u} 1 where
  eval := fun v ↦ mUnpair1 (v 0)
  graph := .bdExLe (.var 0) (mPairEqFormula (.var 1) (.var 2) (.var 0))
  graph_delta0 := .bdExLe _ (isSigma0_mPairEqFormula _ _ _)
  bound := .add (.var 0) .one
  graph_iff := by
    intro M _ hI0 v y
    simp only [FOHolds, L2Formula.holds_bdExLe, holds_mPairEqFormula_iff hI0,
      L2Term.eval_var]
    change (∃ z ≤ v 0, mPair y z = v 0) ↔ mUnpair1 (v 0) = y
    constructor
    · rintro ⟨z, _, heq⟩
      rw [← heq, mUnpair1_mPair hI0]
    · intro heq
      exact ⟨mUnpair2 (v 0), mUnpair2_le hI0 _, by rw [← heq, mPair_mUnpair hI0]⟩
  lt_bound := by
    intro M _ hI0 v
    exact lt_of_le_of_lt (mUnpair1_le hI0 _) (ExpArith.lt_add_one _)

noncomputable def unpairRightBase : UniformBoundedFunction.{u} 1 where
  eval := fun v ↦ mUnpair2 (v 0)
  graph := .bdExLe (.var 0) (mPairEqFormula (.var 2) (.var 1) (.var 0))
  graph_delta0 := .bdExLe _ (isSigma0_mPairEqFormula _ _ _)
  bound := .add (.var 0) .one
  graph_iff := by
    intro M _ hI0 v y
    simp only [FOHolds, L2Formula.holds_bdExLe, holds_mPairEqFormula_iff hI0,
      L2Term.eval_var]
    change (∃ z ≤ v 0, mPair z y = v 0) ↔ mUnpair2 (v 0) = y
    constructor
    · rintro ⟨z, _, heq⟩
      rw [← heq, mUnpair2_mPair hI0]
    · intro heq
      exact ⟨mUnpair1 (v 0), mUnpair1_le hI0 _, by rw [← heq, mPair_mUnpair hI0]⟩
  lt_bound := by
    intro M _ hI0 v
    exact lt_of_le_of_lt (mUnpair2_le hI0 _) (ExpArith.lt_add_one _)

noncomputable def seqBase : UniformBoundedFunction.{u} 3 where
  eval := fun v ↦ seqAt (v 0) (v 1) (v 2)
  graph := seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var 3)
  graph_delta0 := isSigma0_seqAtEqFormula _ _ _ _
  bound := .exp2 (.var 0)
  graph_iff := by
    intro M _ hI0 v y
    simp only [FOHolds, holds_seqAtEqFormula_iff hI0, L2Term.eval_var]
    rfl
  lt_bound := by intro M _ hI0 v; exact seqAt_lt hI0 _ _ _

noncomputable def cardBase : UniformBoundedFunction.{u} 2 where
  eval := fun v ↦ cardMask (v 0) (v 1)
  graph := cardMaskEqFormula (.var 0) (.var 1) (.var 2)
  graph_delta0 := isSigma0_cardMaskEqFormula _ _ _
  bound := .add (.var 0) .one
  graph_iff := by
    intro M _ hI0 v y
    simp only [FOHolds, holds_cardMaskEqFormula_iff hI0, L2Term.eval_var]
    rfl
  lt_bound := by
    intro M _ hI0 v
    exact lt_of_le_of_lt (cardMask_le hI0 _ _) (ExpArith.lt_add_one _)

noncomputable def add {r : ℕ} (F G : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  (term (.add (.var 0) (.var 1))).comp ![F, G]

noncomputable def mul {r : ℕ} (F G : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  (term (.mul (.var 0) (.var 1))).comp ![F, G]

noncomputable def exp2 {r : ℕ} (F : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  (term (.exp2 (.var 0))).comp ![F]

noncomputable def pair {r : ℕ} (F G : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  pairBase.comp ![F, G]

noncomputable def unpairLeft {r : ℕ} (F : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  unpairLeftBase.comp ![F]

noncomputable def unpairRight {r : ℕ} (F : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  unpairRightBase.comp ![F]

noncomputable def seq {r : ℕ} (K C J : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  seqBase.comp ![K, C, J]

noncomputable def rowAt {r : ℕ} (R J : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  seq R.unpairLeft R.unpairRight J

noncomputable def bit {r : ℕ} (A J : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  seq (term .one) A J

noncomputable def card {r : ℕ} (B A : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  cardBase.comp ![B, A]

variable {M : Type u} [ExpArith M] {r : ℕ}

@[simp] theorem eval_term (t : L2Term r) (v : Fin r → M) : (term t).eval v = t.eval v := rfl
@[simp] theorem eval_var (i : Fin r) (v : Fin r → M) : (var i).eval v = v i := rfl
@[simp] theorem eval_const (k : ℕ) (v : Fin r → M) : (const k).eval v = (k : M) := by
  simp [const, term]
@[simp] theorem eval_comp {q : ℕ} (F : UniformBoundedFunction.{u} q)
    (G : Fin q → UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (F.comp G).eval v = F.eval (fun i ↦ (G i).eval v) := rfl
@[simp] theorem eval_add (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (F.add G).eval v = F.eval v + G.eval v := rfl
@[simp] theorem eval_mul (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (F.mul G).eval v = F.eval v * G.eval v := rfl
@[simp] theorem eval_exp2 (F : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    F.exp2.eval v = ExpArith.exp2 (F.eval v) := rfl
@[simp] theorem eval_pair (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (F.pair G).eval v = mPair (F.eval v) (G.eval v) := rfl
@[simp] theorem eval_unpairLeft (F : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    F.unpairLeft.eval v = mUnpair1 (F.eval v) := rfl
@[simp] theorem eval_unpairRight (F : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    F.unpairRight.eval v = mUnpair2 (F.eval v) := rfl
@[simp] theorem eval_seq (K C J : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (seq K C J).eval v = seqAt (K.eval v) (C.eval v) (J.eval v) := rfl
@[simp] theorem eval_rowAt (R J : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (rowAt R J).eval v = Pigeonhole_Principle.rowAt (R.eval v) (J.eval v) := rfl
@[simp] theorem eval_bit (A J : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (bit A J).eval v = bitM (A.eval v) (J.eval v) := (bitM_eq_seqAt_one _ _).symm
@[simp] theorem eval_card (B A : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (card B A).eval v = cardMask (B.eval v) (A.eval v) := rfl

end Pigeonhole_Principle.UniformBoundedFunction
