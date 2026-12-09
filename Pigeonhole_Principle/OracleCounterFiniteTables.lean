module

public import Pigeonhole_Principle.OracleCounterProgramTables
public import Pigeonhole_Principle.UniformBoundedConditional

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

variable {r n p : ℕ} {M : Type u} [ExpArith M]

noncomputable def finiteSelect : {n : ℕ} → (Fin n → UniformBoundedFunction.{u} p) →
    UniformBoundedFunction.{u} p → UniformBoundedFunction.{u} p → UniformBoundedFunction.{u} p
  | 0, _, _, D => D
  | n + 1, F, X, D => .ite (.eq X (.const 0)) (F 0)
      (finiteSelect (fun j : Fin n ↦ F j.succ) (X.subM (.const 1)) D)

theorem eval_finiteSelect (F : Fin n → UniformBoundedFunction.{u} p)
    (X D : UniformBoundedFunction.{u} p) (v : Fin p → M) (i : Fin n)
    (hi : X.eval v = (i.val : M)) : (finiteSelect F X D).eval v = (F i).eval v := by
  classical
  induction n generalizing X with
  | zero => exact i.elim0
  | succ n ih =>
      cases i using Fin.cases with
      | zero => simp [finiteSelect, hi]
      | succ i =>
          have hn : (i.val : M) + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self)
          simp only [finiteSelect, UniformBoundedFunction.eval_ite,
            UniformBoundedPredicate.eval_eq, UniformBoundedFunction.eval_const, Nat.cast_zero,
            hi, Fin.val_succ, Nat.cast_succ, hn, ite_false]
          apply ih
          simp [hi, Nat.cast_succ]

def Command.uniformInstruction (cmd : Command r n) : Instruction (UniformBoundedFunction.{u} p) r :=
  match cmd with
  | .inc i q => .inc i (.const q.val)
  | .dec i q q0 => .dec i (.const q.val) (.const q0.val)
  | .query i q q0 => .query i (.const q.val) (.const q0.val)

@[simp] theorem eval_uniformInstruction (cmd : Command r n) (v : Fin p → M) :
    cmd.uniformInstruction.mapControls (fun F ↦ F.eval v) = cmd.toNumeric := by
  cases cmd <;> simp [Command.uniformInstruction, Command.toNumeric, Instruction.mapControls]

noncomputable def finiteProgramRow (P : Program r n) : UniformBoundedFunction.{u} 1 :=
  finiteSelect (fun i ↦ encodeInstructionFunction (P i).uniformInstruction) (.var 0)
    (encodeInstructionFunction (r := r) .halt)

noncomputable def finiteProgramFunction (P : Program r n) : UniformCodedProgram.{u} r 0 :=
  .ofTable r (finiteProgramRow P) (.const n)

noncomputable def Program.toCoded (P : Program r n) : CodedProgram r M :=
  (finiteProgramFunction P).eval ![]

@[simp] theorem Program.toCoded_length (P : Program r n) : (P.toCoded : CodedProgram r M).length = n := by
  simp [Program.toCoded, finiteProgramFunction, UniformCodedProgram.eval, UniformCodedProgram.ofTable]

theorem Program.toCoded_lookup (hI0 : ModelsISigma 0 M ∅) (P : Program r n) (q : Fin n) :
    (P.toCoded : CodedProgram r M).lookup (q.succ.val : M) = (P q).toNumeric := by
  have hp : 0 < (q.succ.val : M) := by exact_mod_cast Nat.succ_pos q.val
  have hn : (q.succ.val : M) ≤ (n : M) := by exact_mod_cast q.isLt
  have hs := UniformCodedProgram.ofTable_lookup (r := r) (finiteProgramRow P) (.const n)
    hI0 (![] : Fin 0 → M) (q.succ.val : M) hp (by simpa only [UniformBoundedFunction.eval_const] using hn)
  change (P.toCoded : CodedProgram r M).lookup (q.succ.val : M) = _ at hs
  rw [hs]
  have hrow : (finiteProgramRow P).eval (Fin.snoc (![] : Fin 0 → M) (subM (q.succ.val : M) 1)) =
      encodeInstruction ((P q).toNumeric : Instruction M r) := by
    unfold finiteProgramRow
    rw [eval_finiteSelect _ _ _ _ q]
    · simp
    · simp [Nat.cast_succ]
  rw [hrow, decode_encodeInstruction hI0]

theorem next_toCoded (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (P : Program r n)
    (c : Configuration r n M) :
    nextNumeric Z P.toCoded c.toNumeric = (next Z P c).toNumeric := by
  rcases c with ⟨q, v⟩
  cases q using Fin.cases with
  | zero => simp [Configuration.toNumeric, next_zero]
  | succ q =>
      have hp0 : 0 < (q.succ.val : M) := by exact_mod_cast Nat.succ_pos q.val
      have hp : (q.succ.val : M) ≠ 0 := ne_of_gt hp0
      rw [nextNumeric_of_ne_zero _ _ _ hp]
      change executeNumeric Z (P.toCoded.lookup (q.succ.val : M)) _ = _
      rw [Program.toCoded_lookup hI0]
      exact execute_toNumeric Z (P q) ⟨q.succ, v⟩

end Pigeonhole_Principle.OracleCounter
