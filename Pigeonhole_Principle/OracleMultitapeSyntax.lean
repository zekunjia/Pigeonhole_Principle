module

public import Pigeonhole_Principle.OracleMultitapeControlCoding
public import Pigeonhole_Principle.UniformOracleSelection

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape.MachineSyntax

open ExpArith

universe u

abbrev UF := UniformBoundedFunction.{u}
abbrev OP := UniformOraclePredicate.{u}

noncomputable def left {p r : ℕ} (i : Fin r) (A : UF p) : UF p :=
  (OracleCounter.Syntax.registerAt i A.unpairRight).unpairLeft

noncomputable def right {p r : ℕ} (i : Fin r) (A : UF p) : UF p :=
  (OracleCounter.Syntax.registerAt i A.unpairRight).unpairRight

noncomputable def config {p r : ℕ} (Q : UF p) (L R : Fin r → UF p) : UF p :=
  Q.pair (OracleCounter.Syntax.encodeRegisters (fun i ↦ (L i).pair (R i)))

noncomputable def go {p : ℕ} (r : ℕ) (Q A : UF p) : UF p :=
  config Q (fun i : Fin r ↦ left i A) (fun i ↦ right i A)

noncomputable def write {p r : ℕ} (i : Fin r) (b : Symbol) (d : Direction) (Q A : UF p) : UF p :=
  let L := left i A
  let R := right i A
  let B : UF p := .const b.val
  let L' := match d with
    | .right => ((UniformBoundedFunction.const 4).mul L).add B
    | .left => L.divM (.const 4)
    | .stay => L
  let R' := match d with
    | .right => R.divM (.const 4)
    | .left => ((UniformBoundedFunction.const 4).mul
        (((UniformBoundedFunction.const 4).mul (R.divM (.const 4))).add B)).add (L.modM (.const 4))
    | .stay => ((UniformBoundedFunction.const 4).mul (R.divM (.const 4))).add B
  config Q (Function.update (fun j ↦ left j A) i L')
    (Function.update (fun j ↦ right j A) i R')

noncomputable def readCode {p : ℕ} (r : ℕ) (A : UF p) : UF p :=
  (UniformBoundedFunction.term (tupleCodeTerm (.add .one .one) (fun i : Fin r ↦ .var i))).comp
    (fun i ↦ (right i A).modM (.const 4))

noncomputable def row {p : ℕ} (r : ℕ) (E A : UF p) : UF p :=
  let L := E.unpairLeft
  let W := E.unpairRight.unpairLeft
  let C := E.unpairRight.unpairRight
  let Q := A.unpairLeft
  let J := (Q.mul (UniformCodedProgram.symbolsBound r p)).add (readCode r A)
  .ite (.lt Q L) (.seq W C J) (encodeInstructionFunction (.halt : Instruction (UF p) r))

variable {M : Type u} [ExpArith M] {p r : ℕ}

@[simp] theorem eval_left (i : Fin r) (A : UF p) (v : Fin p → M) :
    (left i A).eval v = ((decode (r := r) (A.eval v)).tapes i).left := by
  simp [left, decode, decodeTapes]

@[simp] theorem eval_right (i : Fin r) (A : UF p) (v : Fin p → M) :
    (right i A).eval v = ((decode (r := r) (A.eval v)).tapes i).right := by
  simp [right, decode, decodeTapes]

@[simp] theorem eval_config (Q : UF p) (L R : Fin r → UF p) (v : Fin p → M) :
    (config Q L R).eval v = encode (⟨Q.eval v, fun i ↦ ⟨(L i).eval v, (R i).eval v⟩⟩ :
      Configuration M r M) := by
  simp [config, encode, encodeTapes]

@[simp] theorem eval_go (r : ℕ) (Q A : UF p) (v : Fin p → M) :
    (go r Q A).eval v = encode (⟨Q.eval v, (decode (r := r) (A.eval v)).tapes⟩ :
      Configuration M r M) := by
  simp [go, eval_config, eval_left, eval_right]

theorem eval_write (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (i : Fin r) (b : Symbol) (d : Direction) (Q A : UF p) (v : Fin p → M) :
    (write i b d Q A).eval v =
      encode (execute Z (.write i b d (Q.eval v)) (decode (r := r) (A.eval v))) := by
  classical
  rw [write.eq_def, eval_config, execute_write]
  congr 1
  apply Configuration.ext
  · rfl
  · funext j
    by_cases hji : j = i
    · subst j
      cases d <;> apply Tape.ext <;>
        simp [Function.update, Tape.act, UniformBoundedFunction.eval_modM hI0]
    · cases d <;> apply Tape.ext <;> simp [Function.update, hji]

theorem eval_readCode (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (A : UF p) (v : Fin p → M) :
    (readCode r A).eval v =
      symbolCode (fun i ↦ ((decode (r := r) (A.eval v)).tapes i).readSymbol) := by
  simp only [readCode, UniformBoundedFunction.eval_comp, UniformBoundedFunction.eval_term,
    eval_tupleCodeTerm, L2Term.eval_add, L2Term.eval_one, L2Term.eval_var,
    UniformBoundedFunction.eval_modM hI0, eval_right, UniformBoundedFunction.eval_const,
    Nat.cast_ofNat, symbolCode, Tape.readSymbol_value hI0, Tape.read]
  rw [one_add_one_eq_two]

theorem eval_row (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (E A : UF p) (v : Fin p → M) :
    decodeInstruction ((row r E A).eval v) =
      (CodedProgram.decode (r := r) (E.eval v)).lookup
        (decode (r := r) (A.eval v)).state
        (fun i ↦ ((decode (r := r) (A.eval v)).tapes i).readSymbol) := by
  classical
  rw [CodedProgram.lookup]
  by_cases h : (decode (r := r) (A.eval v)).state < (CodedProgram.decode (r := r) (E.eval v)).length
  · rw [ite_eq_left h]
    have h' : mUnpair1 (A.eval v) < mUnpair1 (E.eval v) := h
    simp only [row, UniformBoundedFunction.eval_ite, UniformBoundedPredicate.eval_lt,
      UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_unpairRight,
      h', ite_true, UniformBoundedFunction.eval_seq, UniformBoundedFunction.eval_add,
      UniformBoundedFunction.eval_mul, UniformCodedProgram.eval_symbolsBound, eval_readCode hI0]
    rfl
  · rw [ite_eq_right h]
    have h' : ¬mUnpair1 (A.eval v) < mUnpair1 (E.eval v) := h
    simp only [row, UniformBoundedFunction.eval_ite, UniformBoundedPredicate.eval_lt,
      UniformBoundedFunction.eval_unpairLeft,
      h', ite_false, eval_encodeInstructionFunction, Instruction.mapControls,
      decode_encodeInstruction hI0]

end Pigeonhole_Principle.OracleMultitape.MachineSyntax
