module

public import Pigeonhole_Principle.OracleCounterMachine
public import Pigeonhole_Principle.OracleProgramFormula

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

namespace Syntax

abbrev UF := UniformBoundedFunction.{u}
abbrev OP := UniformOraclePredicate.{u}

noncomputable def encodeRegisters {p : ℕ} : {r : ℕ} → (Fin r → UF p) → UF p
  | 0, _ => .const 0
  | r + 1, V => .pair (V 0) (encodeRegisters (fun i : Fin r ↦ V i.succ))

noncomputable def registerAt {p : ℕ} : {r : ℕ} → Fin r → UF p → UF p
  | r + 1, i, F => Fin.cases F.unpairLeft
      (fun j : Fin r ↦ registerAt j F.unpairRight) i

noncomputable def registers {r p : ℕ} (F : UF p) : Fin r → UF p :=
  fun i ↦ registerAt i F.unpairRight

noncomputable def configuration {r n p : ℕ} (q : Fin (n + 1)) (V : Fin r → UF p) : UF p :=
  .pair (.const q.val) (encodeRegisters V)

noncomputable def eq {p : ℕ} (F G : UF p) : OP p :=
  .arithmetic (.eq F G)

noncomputable def command {r n p : ℕ} (cmd : Command r n) (A B : UF p) : OP p :=
  match cmd with
  | .inc i q => eq B (configuration q
      (Function.update (registers (r := r) A) i (((registers (r := r) A) i).add (.const 1))))
  | .dec i q q0 =>
      ((eq ((registers (r := r) A) i) (.const 0)).and (eq B (configuration q0 (registers (r := r) A)))).or
      ((eq ((registers (r := r) A) i) (.const 0)).not.and (eq B (configuration q
        (Function.update (registers (r := r) A) i (((registers (r := r) A) i).subM (.const 1))))))
  | .query i qyes qno =>
      ((UniformOraclePredicate.oracleMem ((registers (r := r) A) i)).and
        (eq B (configuration qyes (registers (r := r) A)))).or
      ((UniformOraclePredicate.oracleMem ((registers (r := r) A) i)).not.and
        (eq B (configuration qno (registers (r := r) A))))

noncomputable def stepPredicate {r n : ℕ} (P : Program r n) : OP 2 :=
  OracleProgram.finiteOr (fun q : Fin (n + 1) ↦
    (eq (.var 0) (configuration q (registers (.var 0) : Fin r → UF 2))).and
      (Fin.cases (eq (.var 1) (.var 0)) (fun j ↦ command (P j) (.var 0) (.var 1)) q))

variable {M : Type u} [ExpArith M] {p r n : ℕ}

@[simp] theorem eval_encodeRegisters (V : Fin r → UF p) (v : Fin p → M) :
    (encodeRegisters V).eval v = OracleCounter.encodeRegisters (fun i ↦ (V i).eval v) := by
  induction r with
  | zero => simp [encodeRegisters, OracleCounter.encodeRegisters]
  | succ r ih => simp [encodeRegisters, OracleCounter.encodeRegisters, ih]

@[simp] theorem eval_registerAt (i : Fin r) (F : UF p) (v : Fin p → M) :
    (registerAt i F).eval v = OracleCounter.registerAt i (F.eval v) := by
  induction r generalizing F with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => simp [registerAt, OracleCounter.registerAt]
    | succ i => simp [registerAt, OracleCounter.registerAt, ih]

@[simp] theorem eval_registers (F : UF p) (v : Fin p → M) (i : Fin r) :
    ((registers F) i).eval v = OracleCounter.registers (F.eval v) i := by
  simp [registers, OracleCounter.registers]

@[simp] theorem eval_configuration (q : Fin (n + 1)) (V : Fin r → UF p) (v : Fin p → M) :
    (configuration q V).eval v = encode (⟨q, fun i ↦ (V i).eval v⟩ : Configuration r n M) := by
  simp [configuration, encode]

@[simp] theorem eval_eq (F G : UF p) (Z : Set M) (v : Fin p → M) :
    (eq F G).eval Z v ↔ F.eval v = G.eval v := Iff.rfl

private theorem eval_update (V : Fin r → UF p) (i : Fin r) (F : UF p) (v : Fin p → M) :
    (fun j ↦ (Function.update V i F j).eval v) =
      Function.update (fun j ↦ (V j).eval v) i (F.eval v) := by
  funext j
  by_cases h : j = i <;> simp [Function.update, h]

@[simp] theorem eval_command (cmd : Command r n) (A B : UF p) (Z : Set M)
    (v : Fin p → M) (q : Fin (n + 1)) :
    (command cmd A B).eval Z v ↔
      B.eval v = encode (execute Z cmd ⟨q, OracleCounter.registers (A.eval v)⟩) := by
  classical
  cases cmd with
  | inc i q' =>
    simp only [command, eval_eq, eval_configuration, execute_inc, eval_update,
      UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_const, Nat.cast_one]
    simp only [eval_registers]
  | dec i q' q0 =>
    simp only [command, UniformOraclePredicate.eval_or, UniformOraclePredicate.eval_and,
      UniformOraclePredicate.eval_not, eval_eq, eval_registers,
      UniformBoundedFunction.eval_const, Nat.cast_zero, execute_dec]
    by_cases h : OracleCounter.registers (A.eval v) i = 0
    · simp only [h, ite_true, true_and, not_true_eq_false, false_and, or_false,
        eval_configuration, eval_registers]
    · simp only [h, ite_false, false_and, not_false_eq_true, true_and, false_or,
        eval_configuration, eval_update, UniformBoundedFunction.eval_subM,
        UniformBoundedFunction.eval_const, Nat.cast_one, eval_registers]
  | query i qyes qno =>
    simp only [command, UniformOraclePredicate.eval_or, UniformOraclePredicate.eval_and,
      UniformOraclePredicate.eval_not, UniformOraclePredicate.eval_oracleMem, eval_registers,
      eval_eq, eval_configuration, execute_query]
    by_cases h : OracleCounter.registers (A.eval v) i ∈ Z <;> simp [h]

theorem eval_stepPredicate (hI0 : ModelsISigma 0 M ∅) (P : Program r n)
    (Z : Set M) (v : Fin 2 → M) :
    (stepPredicate P).eval Z v ↔ EncodedStep Z P (v 0) (v 1) := by
  rw [stepPredicate, OracleProgram.eval_finiteOr]
  constructor
  · rintro ⟨q, hq, hb⟩
    have ha : v 0 = encode (⟨q, OracleCounter.registers (v 0)⟩ : Configuration r n M) := by
      simpa only [eval_eq, UniformBoundedFunction.eval_var, eval_configuration, eval_registers]
        using hq
    refine ⟨⟨q, OracleCounter.registers (v 0)⟩, ha.symm, ?_⟩
    cases q using Fin.cases with
    | zero =>
      have hb' : v 1 = v 0 := hb
      simpa only [next_zero] using ha.symm.trans hb'.symm
    | succ j =>
      have hb' := (eval_command (P j) (.var 0) (.var 1) Z v j.succ).mp hb
      simpa only [UniformBoundedFunction.eval_var, next_succ] using hb'.symm
  · rintro ⟨c, ha, hb⟩
    refine ⟨c.pc, ?_, ?_⟩
    · simp only [eval_eq, UniformBoundedFunction.eval_var, eval_configuration,
        eval_registers, ← ha, registers_encode hI0]
    · rcases c with ⟨q, regs⟩
      cases q using Fin.cases with
      | zero => simpa only [Fin.cases_zero, eval_eq, UniformBoundedFunction.eval_var,
          next_zero, ← ha] using hb.symm
      | succ j =>
        rw [Fin.cases_succ, eval_command (P j) (.var 0) (.var 1) Z _ j.succ]
        simpa only [UniformBoundedFunction.eval_var, ← ha, registers_encode hI0,
          next_succ] using hb.symm

end Syntax

variable {M : Type u} [ExpArith M] {r n : ℕ}

theorem encodedStep_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (P : Program r n) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦ EncodedStep Z P (v 0) (v 1)) :=
  ((Syntax.stepPredicate P).definable hI0 Z).congr (Syntax.eval_stepPredicate hI0 P Z)

end Pigeonhole_Principle.OracleCounter
