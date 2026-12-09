module

public import Pigeonhole_Principle.OracleMultitapeSyntax

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape.MachineSyntax

open ExpArith

universe u

noncomputable def eq {p : ℕ} (F G : UF.{u} p) : OP.{u} p := .arithmetic (.eq F G)

noncomputable def command {p r : ℕ} (cmd : Instruction (UF.{u} p) r) (A B : UF.{u} p) : OP.{u} p :=
  match cmd with
  | .halt => eq (go r A.unpairLeft A) B
  | .go q => eq (go r q A) B
  | .write i b d q => eq (write i b d q A) B
  | .query i yes no => .branch (Syntax.query (left i A) (right i A))
      (eq (go r yes A) B) (eq (go r no A) B)

noncomputable def validRegister {p : ℕ} (r : ℕ) (E : UF.{u} p) : OP.{u} p :=
  OracleProgram.finiteOr (fun i : Fin r ↦ eq (.const i.val) E.unpairRight.unpairLeft)

noncomputable def validSymbol {p : ℕ} (E : UF.{u} p) : OP.{u} p :=
  OracleProgram.finiteOr (fun b : Symbol ↦ eq (.const b.val) E.unpairRight.unpairRight.unpairLeft)

noncomputable def writeTag {p : ℕ} (E : UF.{u} p) : OP.{u} p :=
  ((eq E.unpairLeft (.const 3)).or (eq E.unpairLeft (.const 4))).or (eq E.unpairLeft (.const 5))

noncomputable def instruction {p : ℕ} (r : ℕ) (E A B : UF.{u} p) : OP.{u} p :=
  let Tag := E.unpairLeft
  let Reg := E.unpairRight.unpairLeft
  let Val := E.unpairRight.unpairRight.unpairLeft
  let Dest := E.unpairRight.unpairRight.unpairRight
  let writes := fun i : Fin r ↦ OracleProgram.finiteOr (fun b : Symbol ↦
    (eq (.const b.val) Val).and
      (((eq Tag (.const 3)).and (command (.write i b .right Dest) A B)).or
      (((eq Tag (.const 4)).and (command (.write i b .left Dest) A B)).or
      ((eq Tag (.const 5)).and (command (.write i b .stay Dest) A B)))))
  let valid := (validRegister r E).and
    ((eq Tag (.const 2)).or ((validSymbol E).and (writeTag E)))
  ((eq Tag (.const 1)).and (command (r := r) (.go E.unpairRight) A B)).or
    ((eq Tag (.const 1)).not.and
      ((OracleProgram.finiteOr (fun i : Fin r ↦ (eq (.const i.val) Reg).and
        (((eq Tag (.const 2)).and (command (.query i Val Dest) A B)).or (writes i)))).or
       (valid.not.and (command (Instruction.halt (r := r)) A B))))

variable {M : Type u} [ExpArith M] {p r : ℕ}

@[simp] theorem eval_eq (F G : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (eq F G).eval Z v ↔ F.eval v = G.eval v := Iff.rfl

@[simp] theorem eval_command (hI0 : ModelsISigma 0 M ∅) (cmd : Instruction (UF.{u} p) r)
    (A B : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (command cmd A B).eval Z v ↔
      encode (execute Z (cmd.mapControls (fun F ↦ F.eval v)) (decode (r := r) (A.eval v))) = B.eval v := by
  classical
  cases cmd with
  | halt => simp [command, Instruction.mapControls, execute_halt, eval_go, decode]
  | go q => simp [command, Instruction.mapControls, execute_go, eval_go]
  | write i b d q => simp only [command, eval_eq, eval_write hI0 Z,
      Instruction.mapControls]
  | query i yes no =>
      simp only [command, UniformOraclePredicate.eval_branch, Syntax.eval_query,
        eval_left, eval_right, eval_eq, eval_go, Instruction.mapControls, execute_query]
      by_cases h : Query Z ((decode (r := r) (A.eval v)).tapes i) <;> simp [h]

@[simp] theorem eval_validRegister (r : ℕ) (E : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (validRegister r E).eval Z v ↔
      ∃ i : Fin r, (i.val : M) = mUnpair1 (mUnpair2 (E.eval v)) := by
  simp [validRegister, OracleProgram.eval_finiteOr]

@[simp] theorem eval_validSymbol (E : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (validSymbol E).eval Z v ↔
      ∃ b : Symbol, (b.val : M) = mUnpair1 (mUnpair2 (mUnpair2 (E.eval v))) := by
  simp [validSymbol, OracleProgram.eval_finiteOr]

@[simp] theorem eval_writeTag (E : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (writeTag E).eval Z v ↔
      mUnpair1 (E.eval v) = 3 ∨ mUnpair1 (E.eval v) = 4 ∨ mUnpair1 (E.eval v) = 5 := by
  simp [writeTag, or_assoc]

theorem eval_instruction (hI0 : ModelsISigma 0 M ∅) (r : ℕ)
    (E A B : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (instruction r E A B).eval Z v ↔
      encode (execute Z (decodeInstruction (r := r) (E.eval v)) (decode (r := r) (A.eval v))) = B.eval v := by
  classical
  simp only [instruction, UniformOraclePredicate.eval_or, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_not, OracleProgram.eval_finiteOr, eval_eq,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_unpairRight, eval_command hI0, eval_validRegister,
    eval_validSymbol, eval_writeTag, Nat.cast_one, Nat.cast_ofNat, Instruction.mapControls]
  by_cases h1 : mUnpair1 (E.eval v) = 1
  · simp [decodeInstruction, h1]
  · simp only [h1, false_and, not_false_eq_true, true_and, false_or,
      decodeInstruction]
    by_cases hr : ∃ i : Fin r, (i.val : M) = mUnpair1 (mUnpair2 (E.eval v))
    · have hs (F : Fin r → Prop) :
          (∃ i : Fin r, (i.val : M) = mUnpair1 (mUnpair2 (E.eval v)) ∧ F i) ↔ F hr.choose := by
        constructor
        · rintro ⟨i, hi, hf⟩
          have he : i = hr.choose := Fin.ext (Nat.cast_injective (hi.trans hr.choose_spec.symm))
          exact he ▸ hf
        · exact fun hf ↦ ⟨hr.choose, hr.choose_spec, hf⟩
      rw [hs]
      simp only [hr, true_and]
      by_cases h2 : mUnpair1 (E.eval v) = 2
      · simp [h2]
      · simp only [h2, false_and, false_or]
        by_cases hb : ∃ b : Symbol, (b.val : M) = mUnpair1 (mUnpair2 (mUnpair2 (E.eval v)))
        · have hsym (F : Symbol → Prop) :
              (∃ b : Symbol, (b.val : M) = mUnpair1 (mUnpair2 (mUnpair2 (E.eval v))) ∧ F b) ↔ F hb.choose := by
            constructor
            · rintro ⟨b, hval, hf⟩
              have he : b = hb.choose := Fin.ext (Nat.cast_injective (hval.trans hb.choose_spec.symm))
              exact he ▸ hf
            · exact fun hf ↦ ⟨hb.choose, hb.choose_spec, hf⟩
          rw [hsym]
          simp only [hb, true_and]
          by_cases h3 : mUnpair1 (E.eval v) = 3
          · simp [h3]
          · by_cases h4 : mUnpair1 (E.eval v) = 4
            · simp [h4]
            · by_cases h5 : mUnpair1 (E.eval v) = 5 <;> simp [h3, h4, h5]
        · have hn : ∀ b : Symbol, ¬(b.val : M) = mUnpair1 (mUnpair2 (mUnpair2 (E.eval v))) :=
            fun b he ↦ hb ⟨b, he⟩
          simp [hn]
    · have hn : ∀ i : Fin r, ¬(i.val : M) = mUnpair1 (mUnpair2 (E.eval v)) :=
        fun i he ↦ hr ⟨i, he⟩
      simp [hn]

noncomputable def step {p : ℕ} (r : ℕ) (E A B : UF.{u} p) : OP.{u} p :=
  (eq (go r A.unpairLeft A) A).and (instruction r (row r E A) A B)

noncomputable def stepPredicate (r : ℕ) : OP.{u} 3 := step r (.var 0) (.var 1) (.var 2)

theorem eval_step (hI0 : ModelsISigma 0 M ∅) (r : ℕ)
    (E A B : UF.{u} p) (Z : Set M) (v : Fin p → M) :
    (step r E A B).eval Z v ↔
      EncodedStep Z (CodedProgram.decode (r := r) (E.eval v)) (A.eval v) (B.eval v) := by
  simp only [step, UniformOraclePredicate.eval_and, eval_eq, eval_go,
    eval_instruction hI0, eval_row hI0, EncodedStep, next]
  rfl

@[simp] theorem eval_stepPredicate (hI0 : ModelsISigma 0 M ∅) (r : ℕ)
    (Z : Set M) (v : Fin 3 → M) :
    (stepPredicate r).eval Z v ↔
      EncodedStep Z (CodedProgram.decode (r := r) (v 0)) (v 1) (v 2) :=
  eval_step hI0 r (.var 0) (.var 1) (.var 2) Z v

end Pigeonhole_Principle.OracleMultitape.MachineSyntax
