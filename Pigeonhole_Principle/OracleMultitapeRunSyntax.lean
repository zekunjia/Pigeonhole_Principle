module

public import Pigeonhole_Principle.OracleMultitapeRuns

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

namespace MachineSyntax

noncomputable def initial {p : ℕ} (r : ℕ) (E X : UF.{u} p) : UF.{u} p :=
  config E.unpairLeft (Fin.cons (Syntax.marked X) (fun _ : Fin r ↦ Syntax.marked (.const 0)))
    (fun _ ↦ .const 0)

noncomputable def haltInstruction {p : ℕ} (r : ℕ) (E : UF.{u} p) : OP.{u} p :=
  ((eq E.unpairLeft (.const 1)).or
    ((validRegister r E).and
      ((eq E.unpairLeft (.const 2)).or ((validSymbol E).and (writeTag E))))).not

variable {M : Type u} [ExpArith M] {p : ℕ}

@[simp] theorem eval_initial (r : ℕ) (E X : UF.{u} p) (v : Fin p → M) :
    (initial r E X).eval v = encode (OracleMultitape.initial r (E.eval v) (X.eval v)) := by
  rw [initial, eval_config]
  congr 1
  apply Configuration.ext
  · simp [OracleMultitape.initial]
  · funext i
    cases i using Fin.cases <;>
      simp [OracleMultitape.initial, inputRegisters, registerTapes, unary]

@[simp] theorem eval_haltInstruction (r : ℕ) (E : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (haltInstruction r E).eval Z v ↔ decodeInstruction (r := r) (E.eval v) = .halt := by
  classical
  simp only [haltInstruction, UniformOraclePredicate.eval_not, UniformOraclePredicate.eval_or,
    UniformOraclePredicate.eval_and, eval_eq, eval_validRegister, eval_validSymbol, eval_writeTag,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_const, Nat.cast_one, Nat.cast_ofNat]
  simp only [decodeInstruction]
  split_ifs <;> simp_all

end MachineSyntax

noncomputable def runPredicate (r : ℕ) : UniformOraclePredicate.{u} 3 :=
  let E : UniformBoundedFunction.{u} 3 := .var 0
  let X : UniformBoundedFunction.{u} 3 := .var 1
  let T : UniformBoundedFunction.{u} 3 := .var 2
  let E' : UniformBoundedFunction.{u} 4 := .var 0
  let T' : UniformBoundedFunction.{u} 4 := .var 2
  let J : UniformBoundedFunction.{u} 4 := .var 3
  let B := ((OracleTuring.Syntax.traceWidth T).mul
    ((OracleTuring.Syntax.traceLength T).add (.const 1))).exp2
  let body := (MachineSyntax.stepPredicate (r + 1)).comp
    ![E'.unpairRight, OracleTuring.Syntax.atTime T' J, OracleTuring.Syntax.atTime T' (J.add (.const 1))]
  (UniformOraclePredicate.arithmetic (.lt (OracleTuring.Syntax.traceData T) B)).and
    ((MachineSyntax.eq (OracleTuring.Syntax.atTime T (.const 0)) (MachineSyntax.initial r E X)).and
      (body.allBound (OracleTuring.Syntax.traceLength T)))

theorem eval_runPredicate {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (r : ℕ) (Z : Set M) (v : Fin 3 → M) :
    (runPredicate r).eval Z v ↔ Run r Z (v 0) (v 1) (v 2) := by
  simp only [runPredicate, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_arithmetic, UniformBoundedPredicate.eval_lt,
    MachineSyntax.eval_eq, UniformOraclePredicate.eval_allBound,
    UniformOraclePredicate.eval_comp, MachineSyntax.eval_stepPredicate hI0,
    OracleTuring.Syntax.eval_traceWidth, OracleTuring.Syntax.eval_traceLength,
    OracleTuring.Syntax.eval_traceData, OracleTuring.Syntax.eval_atTime,
    MachineSyntax.eval_initial, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_mul, UniformBoundedFunction.eval_add,
    UniformBoundedFunction.eval_unpairRight, Nat.cast_zero, Nat.cast_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp [Run, Fin.snoc, traceData, traceWidth, traceLength, atTime, machineTable]
  intro _ _
  rfl

noncomputable def haltingPredicate (r : ℕ) : UniformOraclePredicate.{u} 4 :=
  let E : UniformBoundedFunction.{u} 4 := .var 0
  let T : UniformBoundedFunction.{u} 4 := .var 3
  let F := OracleTuring.Syntax.finalConfiguration T
  ((runPredicate r).comp ![E, .var 1, T]).and
    ((MachineSyntax.haltInstruction (r + 1) (MachineSyntax.row (r + 1) E.unpairRight F)).and
      ((MachineSyntax.eq (MachineSyntax.left (0 : Fin (r + 1)) F) (Syntax.marked (.var 2))).and
        (MachineSyntax.eq (MachineSyntax.right (0 : Fin (r + 1)) F) (.const 0))))

theorem eval_haltingPredicate {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (r : ℕ) (Z : Set M) (v : Fin 4 → M) :
    (haltingPredicate r).eval Z v ↔ Halts r Z (v 0) (v 1) (v 2) (v 3) := by
  simp only [haltingPredicate, UniformOraclePredicate.eval_and, UniformOraclePredicate.eval_comp,
    eval_runPredicate hI0, MachineSyntax.eval_haltInstruction, MachineSyntax.eval_row hI0,
    MachineSyntax.eval_eq, MachineSyntax.eval_left, MachineSyntax.eval_right,
    OracleTuring.Syntax.eval_finalConfiguration, Syntax.eval_marked,
    UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_const,
    UniformBoundedFunction.eval_unpairRight, Nat.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change ((finalConfiguration r (v 3)).tapes 0).left = marked (v 2) ∧
    ((finalConfiguration r (v 3)).tapes 0).right = 0 ↔
    (finalConfiguration r (v 3)).tapes 0 = unary (v 2)
  exact ⟨fun h ↦ Tape.ext h.1 h.2, fun h ↦ ⟨congrArg Tape.left h, congrArg Tape.right h⟩⟩

theorem halts_definable {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (r : ℕ) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 4 → M ↦ Halts r Z (v 0) (v 1) (v 2) (v 3)) :=
  ((haltingPredicate r).definable hI0 Z).congr (eval_haltingPredicate hI0 r Z)

theorem computes_sigma1 {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (r : ℕ) (Z : Set M) :
    OracleSigmaDefinable 1 Z (fun v : Fin 3 → M ↦ Computes r Z (v 0) (v 1) (v 2)) := by
  have h := OracleSigmaDefinable.ex (n := 0) (OracleArithDefinable.of_delta0 (halts_definable hI0 r Z))
  exact h.congr (fun _ ↦ by simp [Computes, Fin.snoc]; rfl)

end Pigeonhole_Principle.OracleMultitape
