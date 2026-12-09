module

public import Pigeonhole_Principle.OracleTuringMachine
public import Pigeonhole_Principle.OracleHierarchy

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

open ExpArith

universe u

variable {M : Type*} [ExpArith M]

noncomputable def traceWidth (t : M) : M := mUnpair1 t
noncomputable def traceLength (t : M) : M := mUnpair1 (mUnpair2 t)
noncomputable def traceData (t : M) : M := mUnpair2 (mUnpair2 t)
noncomputable def atTime (t j : M) : M := seqAt (traceWidth t) (traceData t) j

def Run (Z : Set M) (e x t : M) : Prop :=
  traceData t < exp2 (traceWidth t * (traceLength t + 1)) ∧ atTime t 0 = initial x ∧
    ∀ j < traceLength t, Step Z e (atTime t j) (atTime t (j + 1))

def Halts (Z : Set M) (e x y t : M) : Prop :=
  Run Z e x t ∧ state (atTime t (traceLength t)) = 0 ∧
    rightTape (atTime t (traceLength t)) = y

def Computes (Z : Set M) (e x y : M) : Prop := ∃ t : M, Halts Z e x y t
def Total (Z : Set M) (e : M) : Prop := ∀ x : M, ∃ y : M, Computes Z e x y

namespace Syntax

noncomputable def traceWidth {r : ℕ} (T : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := T.unpairLeft
noncomputable def traceLength {r : ℕ} (T : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := T.unpairRight.unpairLeft
noncomputable def traceData {r : ℕ} (T : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := T.unpairRight.unpairRight
noncomputable def atTime {r : ℕ} (T J : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := .seq (traceWidth T) (traceData T) J
noncomputable def finalConfiguration {r : ℕ} (T : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := atTime T (traceLength T)

variable {N : Type u} [ExpArith N] {r : ℕ}

@[simp] theorem eval_traceWidth (T : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (traceWidth T).eval v = OracleTuring.traceWidth (T.eval v) := rfl
@[simp] theorem eval_traceLength (T : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (traceLength T).eval v = OracleTuring.traceLength (T.eval v) := rfl
@[simp] theorem eval_traceData (T : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (traceData T).eval v = OracleTuring.traceData (T.eval v) := rfl
@[simp] theorem eval_atTime (T J : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (atTime T J).eval v = OracleTuring.atTime (T.eval v) (J.eval v) := rfl
@[simp] theorem eval_finalConfiguration (T : UniformBoundedFunction.{u} r) (v : Fin r → N) :
    (finalConfiguration T).eval v = OracleTuring.atTime (T.eval v) (OracleTuring.traceLength (T.eval v)) := rfl

end Syntax

noncomputable def runPredicate : UniformOraclePredicate.{u} 3 :=
  let X : UniformBoundedFunction.{u} 3 := .var 1
  let T : UniformBoundedFunction.{u} 3 := .var 2
  let T' : UniformBoundedFunction.{u} 4 := .var 2
  let J : UniformBoundedFunction.{u} 4 := .var 3
  let B := ((Syntax.traceWidth T).mul ((Syntax.traceLength T).add (.const 1))).exp2
  let body := stepPredicate.comp ![.var 0, Syntax.atTime T' J, Syntax.atTime T' (J.add (.const 1))]
  (UniformOraclePredicate.arithmetic (UniformBoundedPredicate.lt (Syntax.traceData T) B)).and
    ((UniformOraclePredicate.arithmetic
      (UniformBoundedPredicate.eq (Syntax.atTime T (.const 0)) (Syntax.initial X))).and
      (body.allBound (Syntax.traceLength T)))

theorem eval_runPredicate {N : Type u} [ExpArith N] (Z : Set N) (v : Fin 3 → N) :
    runPredicate.eval Z v ↔ Run Z (v 0) (v 1) (v 2) := by
  simp only [runPredicate, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_arithmetic, UniformBoundedPredicate.eval_lt,
    UniformBoundedPredicate.eval_eq, UniformOraclePredicate.eval_allBound,
    UniformOraclePredicate.eval_comp, eval_stepPredicate,
    Syntax.eval_traceWidth, Syntax.eval_traceLength, Syntax.eval_traceData,
    Syntax.eval_atTime, Syntax.eval_initial, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_mul, UniformBoundedFunction.eval_add,
    Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp [Run, Fin.snoc]
  intro _ _
  rfl

noncomputable def haltingPredicate : UniformOraclePredicate.{u} 4 :=
  let T : UniformBoundedFunction.{u} 4 := .var 3
  let F := Syntax.finalConfiguration T
  (runPredicate.comp ![.var 0, .var 1, T]).and
    ((UniformOraclePredicate.arithmetic
      (UniformBoundedPredicate.eq (Syntax.state F) (.const 0))).and
      (UniformOraclePredicate.arithmetic (UniformBoundedPredicate.eq (Syntax.rightTape F) (.var 2))))

theorem eval_haltingPredicate {N : Type u} [ExpArith N] (Z : Set N) (v : Fin 4 → N) :
    haltingPredicate.eval Z v ↔ Halts Z (v 0) (v 1) (v 2) (v 3) := by
  simp only [haltingPredicate, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_arithmetic, UniformBoundedPredicate.eval_eq,
    UniformOraclePredicate.eval_comp, eval_runPredicate, Syntax.eval_state,
    Syntax.eval_rightTape, Syntax.eval_finalConfiguration, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_const, Nat.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Halts]
  rfl

theorem halts_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 4 → M ↦ Halts Z (v 0) (v 1) (v 2) (v 3)) :=
  (haltingPredicate.definable hI0 Z).congr (eval_haltingPredicate Z)

theorem computes_sigma1 (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleSigmaDefinable 1 Z (fun v : Fin 3 → M ↦ Computes Z (v 0) (v 1) (v 2)) := by
  have h := OracleSigmaDefinable.ex (n := 0) (OracleArithDefinable.of_delta0 (halts_definable hI0 Z))
  exact h.congr (fun _ ↦ by simp [Computes, Fin.snoc]; rfl)

theorem Run.unique_prefix (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x t t' : M}
    (h : Run Z e x t) (h' : Run Z e x t') :
    ∀ j : M, j ≤ traceLength t → j ≤ traceLength t' → atTime t j = atTime t' j := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ traceLength t → v 0 ≤ traceLength t' → atTime t (v 0) = atTime t' (v 0)) :=
    ((Delta0Function.var 0).le (.const (traceLength t))).imp
      (((Delta0Function.var 0).le (.const (traceLength t'))).imp
        ((Delta0Function.seq hI0 (.const (traceWidth t)) (.const (traceData t)) (.var 0)).eq
          (.seq hI0 (.const (traceWidth t')) (.const (traceData t')) (.var 0))))
  apply hp.induction hI0
  · intro _ _
    exact h.2.1.trans h'.2.1.symm
  · intro j hj hjt hjt'
    have ht := add_one_le_iff.mp hjt
    have ht' := add_one_le_iff.mp hjt'
    change j ≤ traceLength t → j ≤ traceLength t' → atTime t j = atTime t' j at hj
    exact (h.2.2 j ht).trans
      ((congrArg (next Z e) (hj ht.le ht'.le)).trans (h'.2.2 j ht').symm)

theorem Run.halted_tail (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x t n : M}
    (h : Run Z e x t) (hn : state (atTime t n) = 0) :
    ∀ j : M, n ≤ j → j ≤ traceLength t → atTime t j = atTime t n := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      n ≤ v 0 → v 0 ≤ traceLength t → atTime t (v 0) = atTime t n) :=
    ((Delta0Function.const n).le (.var 0)).imp
      (((Delta0Function.var 0).le (.const (traceLength t))).imp
        ((Delta0Function.seq hI0 (.const (traceWidth t)) (.const (traceData t)) (.var 0)).eq
          (.const (atTime t n))))
  apply hp.induction hI0
  · intro hn0 _
    have hz : n = 0 := le_antisymm hn0 zero_le
    simp only [Matrix.cons_val_zero, hz]
  · intro j hj hnj hjt
    rcases lt_or_eq_of_le hnj with hlt | heq
    · have hnj' := lt_add_one_iff.mp hlt
      have hjt' := add_one_le_iff.mp hjt
      change n ≤ j → j ≤ traceLength t → atTime t j = atTime t n at hj
      calc
        atTime t (j + 1) = next Z e (atTime t j) := h.2.2 j hjt'
        _ = atTime t n := by rw [hj hnj' hjt'.le, next_halted hn]
    · rw [heq]

theorem Halts.output_eq_of_le (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x y y' t t' : M}
    (h : Halts Z e x y t) (h' : Halts Z e x y' t') (hle : traceLength t ≤ traceLength t') : y = y' := by
  have hp := h.1.unique_prefix hI0 h'.1 (traceLength t) le_rfl hle
  have hh : state (atTime t' (traceLength t)) = 0 := by rw [← hp]; exact h.2.1
  have ht := h'.1.halted_tail hI0 hh (traceLength t') hle le_rfl
  calc
    y = rightTape (atTime t (traceLength t)) := h.2.2.symm
    _ = rightTape (atTime t' (traceLength t)) := congrArg rightTape hp
    _ = rightTape (atTime t' (traceLength t')) := congrArg rightTape ht.symm
    _ = y' := h'.2.2

theorem Computes.deterministic (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {e x y y' : M}
    (h : Computes Z e x y) (h' : Computes Z e x y') : y = y' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  rcases le_total (traceLength t) (traceLength t') with hle | hle
  · exact ht.output_eq_of_le hI0 ht' hle
  · exact (ht'.output_eq_of_le hI0 ht hle).symm

theorem exists_run {Z : Set M} (hI : ModelsOracleISigma 1 M Z) (e x N : M) :
    ∃ t : M, traceLength t = N ∧ Run Z e x t := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  let φ : OracleFormula 4 := stepPredicate.formula.renameVars ![0, 2, 3]
  have hφ : φ.IsSigma0 := stepPredicate.delta0.renameVars _
  have hev (v : Fin 4 → M) : OracleHolds φ v Z ↔ Step Z (v 0) (v 2) (v 3) := by
    rw [OracleHolds, L2Formula.holds_renameVars]
    change OracleHolds stepPredicate.formula (v ∘ ![0, 2, 3]) Z ↔ _
    rw [stepPredicate.holds_iff hI0 Z, eval_stepPredicate]
    rfl
  obtain ⟨K, C, hC, h0, hstep⟩ := ModelsISigma.exists_primRec_trace hI.zero hI
    φ hφ ![e] ![Z] (by intro j; fin_cases j; simp) (initial x) N (by
      intro j _ c
      refine ⟨next Z e c, ?_⟩
      change OracleHolds φ _ Z
      rw [hev]
      simp [Fin.snoc, Step])
  refine ⟨mPair K (mPair N C), ?_, ?_⟩
  · simp only [traceLength, mUnpair2_mPair hI0, mUnpair1_mPair hI0]
  · simp only [Run, traceWidth, traceLength, traceData, atTime,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    refine ⟨hC, h0, fun j hj ↦ ?_⟩
    have hs := (hev _).mp (hstep j hj)
    simpa [Fin.snoc] using hs

end Pigeonhole_Principle.OracleTuring
