module

public import Pigeonhole_Principle.OracleProgramRules
public import Pigeonhole_Principle.UniformOraclePredicates

@[expose] public section

set_option maxHeartbeats 1000000

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

abbrev UF := UniformBoundedFunction.{u}
abbrev OP := UniformOraclePredicate.{u}

noncomputable def dataFunction {r : ℕ} (F : UF r) : UF r := (F.subM (.const 1)).unpairRight
noncomputable def tagFunction {r : ℕ} (F : UF r) : UF r := (F.subM (.const 1)).unpairLeft
noncomputable def leftFunction {r : ℕ} (F : UF r) : UF r := (dataFunction F).unpairLeft
noncomputable def rightFunction {r : ℕ} (F : UF r) : UF r := (dataFunction F).unpairRight

noncomputable def eq {r : ℕ} (F G : UF r) : OP r :=
  .arithmetic (UniformBoundedPredicate.eq F G)
noncomputable def lt {r : ℕ} (F G : UF r) : OP r :=
  .arithmetic (UniformBoundedPredicate.lt F G)
noncomputable def le {r : ℕ} (F G : UF r) : OP r :=
  .arithmetic (UniformBoundedPredicate.le F G)
noncomputable def truthOutput {r : ℕ} (Y : UF r) (P : OP r) : OP r :=
  ((eq Y (.const 1)).and P).or ((eq Y (.const 0)).and P.not)

noncomputable def valuePredicate : OP 5 :=
  ((eq (.bit (.var 1) (.var 5)) (.const 1)).and
    ((eq (.unpairLeft (.var 5)) (.var 2)).and
      ((eq (.unpairLeft (.unpairRight (.var 5))) (.var 3)).and
        (eq (.unpairRight (.unpairRight (.var 5))) (.var 4))))).exBound (.var 0)

noncomputable def valueAt {r : ℕ} (B T P X Y : UF r) : OP r :=
  valuePredicate.comp ![B, T, P, X, Y]

noncomputable def unaryRule (F : UF 1) : OP 5 :=
  ((valueAt (.var 0) (.var 1) (dataFunction (.var 2)) (.var 3) (.var 5)).and
    (eq (.var 4) (F.comp ![.var 5]))).exBound (.var 0)

noncomputable def binaryRule (F : UF 2) : OP 5 :=
  (((valueAt (.var 0) (.var 1) (leftFunction (.var 2)) (.var 3) (.var 5)).and
    ((valueAt (.var 0) (.var 1) (rightFunction (.var 2)) (.var 3) (.var 6)).and
      (eq (.var 4) (F.comp ![.var 5, .var 6])))).exBound (.var 0)).exBound (.var 0)

noncomputable def unaryTruth (P : OP 6) : OP 5 :=
  ((valueAt (.var 0) (.var 1) (dataFunction (.var 2)) (.var 3) (.var 5)).and
    (truthOutput (.var 4) P)).exBound (.var 0)

noncomputable def binaryTruth (P : OP 7) : OP 5 :=
  (((valueAt (.var 0) (.var 1) (leftFunction (.var 2)) (.var 3) (.var 5)).and
    ((valueAt (.var 0) (.var 1) (rightFunction (.var 2)) (.var 3) (.var 6)).and
      (truthOutput (.var 4) P))).exBound (.var 0)).exBound (.var 0)

noncomputable def bodyNonzero : OP 7 :=
  ((valueAt (.var 0) (.var 1) (rightFunction (.var 2))
    (.pair (.var 6) (.var 3)) (.var 7)).and (eq (.var 7) (.const 0)).not).exBound (.var 0)

noncomputable def bodyZero : OP 7 :=
  valueAt (.var 0) (.var 1) (rightFunction (.var 2)) (.pair (.var 6) (.var 3)) (.const 0)

noncomputable def allRule : OP 5 :=
  ((valueAt (.var 0) (.var 1) (leftFunction (.var 2)) (.var 3) (.var 5)).and
    (((eq (.var 4) (.const 1)).and (bodyNonzero.allBound (.var 5))).or
      ((eq (.var 4) (.const 0)).and (bodyZero.exBound (.var 5))))).exBound (.var 0)

noncomputable def exRule : OP 5 :=
  ((valueAt (.var 0) (.var 1) (leftFunction (.var 2)) (.var 3) (.var 5)).and
    (((eq (.var 4) (.const 1)).and (bodyNonzero.exBound (.var 5))).or
      ((eq (.var 4) (.const 0)).and (bodyZero.allBound (.var 5))))).exBound (.var 0)

noncomputable def composeRule : OP 5 :=
  ((valueAt (.var 0) (.var 1) (rightFunction (.var 2)) (.var 3) (.var 5)).and
    (valueAt (.var 0) (.var 1) (leftFunction (.var 2)) (.var 5) (.var 4))).exBound (.var 0)

noncomputable def minimumRule : OP 5 :=
  (valueAt (.var 0) (.var 1) (dataFunction (.var 2)) (.pair (.var 4) (.var 3)) (.const 0)).and
    ((((valueAt (.var 0) (.var 1) (dataFunction (.var 2)) (.pair (.var 5) (.var 3)) (.var 6)).and
      (eq (.var 6) (.const 0)).not).exBound (.var 0)).allBound (.var 4))

noncomputable def rulePredicate (kind : Kind) : OP 5 :=
  match kind.val with
  | 0 => eq (.var 4) (dataFunction (.var 2))
  | 1 => eq (.var 4) (.var 3)
  | 2 => binaryRule ((UniformBoundedFunction.var 0).add (.var 1))
  | 3 => binaryRule ((UniformBoundedFunction.var 0).mul (.var 1))
  | 4 => unaryRule (UniformBoundedFunction.var 0).exp2
  | 5 => unaryRule (UniformBoundedFunction.var 0).unpairLeft
  | 6 => unaryRule (UniformBoundedFunction.var 0).unpairRight
  | 7 => binaryTruth (eq (.var 5) (.var 6))
  | 8 => binaryTruth (le (.var 5) (.var 6))
  | 9 => unaryTruth (.oracleMem (.var 5))
  | 10 => unaryTruth (eq (.var 5) (.const 0))
  | 11 => binaryTruth ((eq (.var 5) (.const 0)).or (eq (.var 6) (.const 0)).not)
  | 12 => allRule
  | 13 => exRule
  | 14 => composeRule
  | _ => minimumRule

noncomputable def finiteOr {r : ℕ} : {k : ℕ} → (Fin k → OP r) → OP r
  | 0, _ => .of_formula .falsum .falsum
  | k + 1, F => (F 0).or (finiteOr (fun i : Fin k ↦ F i.succ))

noncomputable def stepPredicate : OP 5 :=
  (lt (.const 0) (.var 2)).and (finiteOr (fun kind : Kind ↦
    (eq (tagFunction (.var 2)) (.const kind.val)).and (rulePredicate kind)))

noncomputable def tracePredicate : OP 2 :=
  (lt (.var 1) (UniformBoundedFunction.var 0).exp2).and
    (((eq (.bit (.var 1) (.var 2)) (.const 1)).imp
      (stepPredicate.comp ![.var 0, .var 1, .unpairLeft (.var 2),
        .unpairLeft (.unpairRight (.var 2)), .unpairRight (.unpairRight (.var 2))])).allBound (.var 0))

noncomputable def rejectionPredicate : OP 3 :=
  (tracePredicate.comp ![.unpairLeft (.var 2), .unpairRight (.var 2)]).and
    (valueAt (.unpairLeft (.var 2)) (.unpairRight (.var 2)) (.var 0) (.var 1) (.const 0))

noncomputable def rejectionFormula : OracleFormula 3 := rejectionPredicate.{u}.formula

theorem rejectionFormula_delta0 : rejectionFormula.{u}.IsSigma0 := rejectionPredicate.delta0

section Semantics

variable {M : Type u} [ExpArith M]

@[simp] theorem eval_dataFunction {r : ℕ} (F : UF r) (v : Fin r → M) :
    (dataFunction F).eval v = data (F.eval v) := by simp [dataFunction, data]
@[simp] theorem eval_tagFunction {r : ℕ} (F : UF r) (v : Fin r → M) :
    (tagFunction F).eval v = tag (F.eval v) := by simp [tagFunction, tag]
@[simp] theorem eval_leftFunction {r : ℕ} (F : UF r) (v : Fin r → M) :
    (leftFunction F).eval v = left (F.eval v) := by simp [leftFunction, left]
@[simp] theorem eval_rightFunction {r : ℕ} (F : UF r) (v : Fin r → M) :
    (rightFunction F).eval v = right (F.eval v) := by simp [rightFunction, right]

@[simp] theorem eval_valuePredicate (Z : Set M) (v : Fin 5 → M) :
    valuePredicate.eval Z v ↔ Value (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [valuePredicate, eq, Value, recordProgram, recordInput, recordOutput, Fin.snoc]
  rfl

@[simp] theorem eval_valueAt {r : ℕ} (B T P X Y : UF r) (Z : Set M) (v : Fin r → M) :
    (valueAt B T P X Y).eval Z v ↔ Value (B.eval v) (T.eval v) (P.eval v) (X.eval v) (Y.eval v) := by
  simp [valueAt]

@[simp] theorem eval_rulePredicate (kind : Kind) (Z : Set M) (v : Fin 5 → M) :
    (rulePredicate kind).eval Z v ↔ Rule kind Z (v 0) (Value (v 0) (v 1)) (v 2) (v 3) (v 4) := by
  fin_cases kind <;>
    simp [rulePredicate, Rule, eq, le, truthOutput, unaryRule, binaryRule, unaryTruth,
      binaryTruth, bodyNonzero, bodyZero, allRule, exRule, composeRule, minimumRule,
      not_or, Fin.snoc] <;> first | rfl | exact fun _ ↦ Iff.rfl

@[simp] theorem eval_finiteOr {r k : ℕ} (F : Fin k → OP r) (Z : Set M) (v : Fin r → M) :
    (finiteOr F).eval Z v ↔ ∃ i, (F i).eval Z v := by
  induction k with
  | zero => simp [finiteOr, UniformOraclePredicate.of_formula, OracleHolds]
  | succ k ih =>
    rw [finiteOr, UniformOraclePredicate.eval_or, ih, Fin.exists_fin_succ]

@[simp] theorem eval_stepPredicate (Z : Set M) (v : Fin 5 → M) :
    stepPredicate.eval Z v ↔ Step Z (v 0) (Value (v 0) (v 1)) (v 2) (v 3) (v 4) := by
  simp [stepPredicate, Step, eq, lt]

@[simp] theorem eval_tracePredicate (Z : Set M) (v : Fin 2 → M) :
    tracePredicate.eval Z v ↔ IsTrace Z (v 0) (v 1) := by
  simp [tracePredicate, IsTrace, eq, lt, recordProgram, recordInput, recordOutput, Fin.snoc]

theorem rejectionFormula_iff (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (e x t : M) :
    OracleHolds rejectionFormula.{u} ![e, x, t] Z ↔
      IsTrace Z (mUnpair1 t) (mUnpair2 t) ∧ Value (mUnpair1 t) (mUnpair2 t) e x 0 := by
  exact (rejectionPredicate.{u}.holds_iff hI0 Z ![e, x, t]).trans (by
    simp [rejectionPredicate])

theorem computes_zero_iff_rejection (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (e x : M) :
    Computes Z e x 0 ↔ ∃ t : M, OracleHolds rejectionFormula.{u} ![e, x, t] Z := by
  constructor
  · rintro ⟨B, T, ht, hv⟩
    refine ⟨mPair B T, (rejectionFormula_iff hI0 Z e x _).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro ht hv
  · rintro ⟨t, ht⟩
    exact ⟨mUnpair1 t, mUnpair2 t, (rejectionFormula_iff hI0 Z e x t).mp ht⟩

end Semantics

end Pigeonhole_Principle.OracleProgram
