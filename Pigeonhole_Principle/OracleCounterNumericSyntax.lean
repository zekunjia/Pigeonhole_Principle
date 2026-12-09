module

public import Pigeonhole_Principle.OracleCounterNumericPaths

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

namespace NumericSyntax

abbrev UF := UniformBoundedFunction.{u}
abbrev OP := UniformOraclePredicate.{u}

noncomputable def configuration {r p : ℕ} (Q : UF p) (V : Fin r → UF p) : UF p :=
  Q.pair (Syntax.encodeRegisters V)

noncomputable def command {r p : ℕ} (cmd : Instruction (UF p) r) (A B : UF p) : OP p :=
  match cmd with
  | .halt => Syntax.eq B (configuration (.const 0) (Syntax.registers (r := r) A))
  | .inc i q => Syntax.eq B (configuration q
      (Function.update (Syntax.registers (r := r) A) i (((Syntax.registers (r := r) A) i).add (.const 1))))
  | .dec i q q0 =>
      ((Syntax.eq ((Syntax.registers (r := r) A) i) (.const 0)).and
        (Syntax.eq B (configuration q0 (Syntax.registers (r := r) A)))).or
      ((Syntax.eq ((Syntax.registers (r := r) A) i) (.const 0)).not.and
        (Syntax.eq B (configuration q (Function.update (Syntax.registers (r := r) A) i
          (((Syntax.registers (r := r) A) i).subM (.const 1))))))
  | .query i qyes qno =>
      ((UniformOraclePredicate.oracleMem ((Syntax.registers (r := r) A) i)).and
        (Syntax.eq B (configuration qyes (Syntax.registers (r := r) A)))).or
      ((UniformOraclePredicate.oracleMem ((Syntax.registers (r := r) A) i)).not.and
        (Syntax.eq B (configuration qno (Syntax.registers (r := r) A))))

noncomputable def validRegister {p : ℕ} (r : ℕ) (E : UF p) : OP p :=
  OracleProgram.finiteOr (fun i : Fin r ↦ Syntax.eq (.const i.val) E.unpairRight.unpairLeft)

noncomputable def validTag {p : ℕ} (E : UF p) : OP p :=
  ((Syntax.eq E.unpairLeft (.const 1)).or (Syntax.eq E.unpairLeft (.const 2))).or
    (Syntax.eq E.unpairLeft (.const 3))

noncomputable def instruction {p : ℕ} (r : ℕ) (E A B : UF p) : OP p :=
  (OracleProgram.finiteOr (fun i : Fin r ↦
    (Syntax.eq (.const i.val) E.unpairRight.unpairLeft).and
      (((Syntax.eq E.unpairLeft (.const 1)).and
        (command (.inc i E.unpairRight.unpairRight.unpairLeft) A B)).or
      (((Syntax.eq E.unpairLeft (.const 2)).and
        (command (.dec i E.unpairRight.unpairRight.unpairLeft E.unpairRight.unpairRight.unpairRight) A B)).or
      ((Syntax.eq E.unpairLeft (.const 3)).and
        (command (.query i E.unpairRight.unpairRight.unpairLeft E.unpairRight.unpairRight.unpairRight) A B)))))).or
    (((validRegister r E).and (validTag E)).not.and (command (Instruction.halt (r := r)) A B))

variable {M : Type u} [ExpArith M] {p r : ℕ}

@[simp] theorem eval_configuration (Q : UF p) (V : Fin r → UF p) (v : Fin p → M) :
    (configuration Q V).eval v = encodeNumeric (⟨Q.eval v, fun i ↦ (V i).eval v⟩ : NumericConfiguration r M) := by
  simp [configuration, encodeNumeric]

private theorem eval_update (V : Fin r → UF p) (i : Fin r) (F : UF p) (v : Fin p → M) :
    (fun j ↦ (Function.update V i F j).eval v) =
      Function.update (fun j ↦ (V j).eval v) i (F.eval v) := by
  funext j
  by_cases h : j = i <;> simp [Function.update, h]

@[simp] theorem eval_command (cmd : Instruction (UF p) r) (A B : UF p) (Z : Set M)
    (v : Fin p → M) (q : M) :
    (command cmd A B).eval Z v ↔ B.eval v =
      encodeNumeric (executeNumeric Z (cmd.mapControls (fun F ↦ F.eval v))
        ⟨q, OracleCounter.registers (A.eval v)⟩) := by
  classical
  cases cmd with
  | halt => simp [command, executeNumeric, Instruction.mapControls, encodeNumeric]
  | inc i q' =>
      simp [command, executeNumeric, Instruction.mapControls, eval_update, encodeNumeric]
  | dec i q' q0 =>
      by_cases h : OracleCounter.registers (A.eval v) i = 0 <;>
        simp [command, executeNumeric, Instruction.mapControls, eval_update, encodeNumeric, h]
  | query i qyes qno =>
      by_cases h : OracleCounter.registers (A.eval v) i ∈ Z <;>
        simp [command, executeNumeric, Instruction.mapControls, encodeNumeric, h]

@[simp] theorem eval_validRegister (r : ℕ) (E : UF p) (Z : Set M) (v : Fin p → M) :
    (validRegister r E).eval Z v ↔ ∃ i : Fin r, (i.val : M) = mUnpair1 (mUnpair2 (E.eval v)) := by
  simp [validRegister, OracleProgram.eval_finiteOr]

@[simp] theorem eval_validTag (E : UF p) (Z : Set M) (v : Fin p → M) :
    (validTag E).eval Z v ↔ mUnpair1 (E.eval v) = 1 ∨ mUnpair1 (E.eval v) = 2 ∨ mUnpair1 (E.eval v) = 3 := by
  simp [validTag, or_assoc]

theorem eval_instruction (r : ℕ) (E A B : UF p) (Z : Set M) (v : Fin p → M) (q : M) :
    (instruction r E A B).eval Z v ↔ B.eval v =
      encodeNumeric (executeNumeric Z (decodeInstruction (r := r) (E.eval v))
        ⟨q, OracleCounter.registers (A.eval v)⟩) := by
  classical
  simp only [instruction, UniformOraclePredicate.eval_or, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_not, OracleProgram.eval_finiteOr, Syntax.eval_eq,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_unpairRight, eval_command _ _ _ _ _ q,
    eval_validRegister, eval_validTag, Nat.cast_one, Nat.cast_ofNat, Instruction.mapControls]
  by_cases hr : ∃ i : Fin r, (i.val : M) = mUnpair1 (mUnpair2 (E.eval v))
  · have he (i : Fin r) : (i.val : M) = mUnpair1 (mUnpair2 (E.eval v)) ↔ i = hr.choose := by
      constructor
      · intro hi
        exact Fin.ext (Nat.cast_injective (hi.trans hr.choose_spec.symm))
      · intro hi
        simpa only [hi] using hr.choose_spec
    simp only [decodeInstruction, dite_eq_left hr]
    have hs (F : Fin r → Prop) :
        (∃ i : Fin r, (i.val : M) = mUnpair1 (mUnpair2 (E.eval v)) ∧ F i) ↔ F hr.choose := by
      constructor
      · rintro ⟨i, hi, hf⟩
        exact (he i).mp hi ▸ hf
      · intro hf
        exact ⟨hr.choose, hr.choose_spec, hf⟩
    rw [hs]
    simp only [hr, true_and]
    by_cases h1 : mUnpair1 (E.eval v) = 1
    · simp [h1]
    · by_cases h2 : mUnpair1 (E.eval v) = 2
      · simp [h2]
      · by_cases h3 : mUnpair1 (E.eval v) = 3 <;> simp [h1, h2, h3]
  · have he : ∀ i : Fin r, ¬(i.val : M) = mUnpair1 (mUnpair2 (E.eval v)) := by
      intro i hi
      exact hr ⟨i, hi⟩
    simp [decodeInstruction, he]

noncomputable def step {p : ℕ} (r : ℕ) (L K C A B : UF p) : OP p :=
  (Syntax.eq A (configuration A.unpairLeft (Syntax.registers (r := r) A))).and
    (((Syntax.eq A.unpairLeft (.const 0)).and (Syntax.eq B A)).or
    ((Syntax.eq A.unpairLeft (.const 0)).not.and
      (((UniformOraclePredicate.arithmetic (.le A.unpairLeft L)).and
        (instruction r (.seq K C (A.unpairLeft.subM (.const 1))) A B)).or
      ((UniformOraclePredicate.arithmetic (.le A.unpairLeft L)).not.and
        (command (Instruction.halt (r := r)) A B)))))

noncomputable def stepPredicate (r : ℕ) : OP 3 :=
  step r (UniformBoundedFunction.var 0).unpairLeft
    (UniformBoundedFunction.var 0).unpairRight.unpairLeft
    (UniformBoundedFunction.var 0).unpairRight.unpairRight (.var 1) (.var 2)

theorem eval_step (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (L K C A B : UF p)
    (Z : Set M) (v : Fin p → M) :
    (step r L K C A B).eval Z v ↔
      EncodedNumericStep Z (⟨L.eval v, K.eval v, C.eval v⟩ : CodedProgram r M) (A.eval v) (B.eval v) := by
  classical
  let c : NumericConfiguration r M := ⟨mUnpair1 (A.eval v), OracleCounter.registers (A.eval v)⟩
  let P : CodedProgram r M := ⟨L.eval v, K.eval v, C.eval v⟩
  have hcanonical : EncodedNumericStep Z P (A.eval v) (B.eval v) ↔
      A.eval v = encodeNumeric c ∧ B.eval v = encodeNumeric (nextNumeric Z P c) := by
    constructor
    · rintro ⟨c', hc', hb⟩
      have he : c = c' := by
        ext j
        · simp [c, ← hc', encodeNumeric, mUnpair1_mPair hI0]
        · simp [c, ← hc', encodeNumeric, OracleCounter.registers,
            mUnpair2_mPair hI0, registerAt_encodeRegisters hI0]
      exact ⟨hc'.symm.trans (congrArg encodeNumeric he.symm),
        hb.symm.trans (congrArg (fun z ↦ encodeNumeric (nextNumeric Z P z)) he.symm)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨c, ha.symm, hb.symm⟩
  change _ ↔ EncodedNumericStep Z P (A.eval v) (B.eval v)
  rw [hcanonical]
  simp only [step, UniformOraclePredicate.eval_and, UniformOraclePredicate.eval_or,
    UniformOraclePredicate.eval_not, UniformOraclePredicate.eval_arithmetic,
    Syntax.eval_eq, eval_configuration, Syntax.eval_registers,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_const,
    UniformBoundedPredicate.eval_le, eval_instruction _ _ _ _ _ _ (mUnpair1 (A.eval v)),
    eval_command _ _ _ _ _ (mUnpair1 (A.eval v)), UniformBoundedFunction.eval_seq,
    UniformBoundedFunction.eval_subM, Nat.cast_zero, Nat.cast_one, Instruction.mapControls]
  change (A.eval v = encodeNumeric c ∧ _) ↔ _
  by_cases hzero : c.pc = 0
  · have hz : mUnpair1 (A.eval v) = 0 := hzero
    simp only [hz, true_and, not_true_eq_false, false_and, or_false]
    rw [show nextNumeric Z P c = c by simp [nextNumeric, hzero]]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha, hb.trans ha⟩
    · rintro ⟨ha, hb⟩
      exact ⟨ha, hb.trans ha.symm⟩
  · have hz : mUnpair1 (A.eval v) ≠ 0 := hzero
    have hp : 0 < c.pc := lt_of_le_of_ne zero_le (Ne.symm hzero)
    simp only [hz, false_and, not_false_eq_true, true_and, false_or]
    rw [nextNumeric_of_ne_zero _ _ _ hzero]
    by_cases hbound : c.pc ≤ P.length
    · have hb : mUnpair1 (A.eval v) ≤ L.eval v := hbound
      simp only [hb, true_and, not_true_eq_false, false_and, or_false]
      simp only [CodedProgram.lookup, hp, hbound, and_self, ite_true]
      rfl
    · have hb : ¬mUnpair1 (A.eval v) ≤ L.eval v := hbound
      simp only [hb, false_and, not_false_eq_true, true_and, false_or]
      simp only [CodedProgram.lookup, hbound, and_false, ite_false]
      rfl

@[simp] theorem eval_stepPredicate (hI0 : ModelsISigma 0 M ∅) (r : ℕ)
    (Z : Set M) (v : Fin 3 → M) :
    (stepPredicate r).eval Z v ↔
      EncodedNumericStep Z (CodedProgram.decode (v 0) : CodedProgram r M) (v 1) (v 2) := by
  simpa only [stepPredicate, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_unpairRight,
    CodedProgram.decode] using eval_step hI0 r (UniformBoundedFunction.var 0).unpairLeft
      (UniformBoundedFunction.var 0).unpairRight.unpairLeft
      (UniformBoundedFunction.var 0).unpairRight.unpairRight (.var 1) (.var 2) Z v

end NumericSyntax

variable {M : Type u} [ExpArith M] {r : ℕ}

theorem encodedNumericStep_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (P : CodedProgram r M) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦ EncodedNumericStep Z P (v 0) (v 1)) := by
  have h := ((NumericSyntax.stepPredicate r).definable hI0 Z).comp
    ![fun _ : Fin 2 → M ↦ P.encode, fun v ↦ v 0, fun v ↦ v 1]
    (by intro j; fin_cases j
        · exact .const P.encode
        · exact .var 0
        · exact .var 1)
  exact h.congr (fun v ↦ by
    simp [NumericSyntax.eval_stepPredicate hI0, CodedProgram.decode_encode hI0])

end Pigeonhole_Principle.OracleCounter
