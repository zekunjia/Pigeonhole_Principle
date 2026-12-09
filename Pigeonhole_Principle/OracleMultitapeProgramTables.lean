module

public import Pigeonhole_Principle.OracleMultitapeCoding
public import Pigeonhole_Principle.OracleCounterProgramTables
public import Pigeonhole_Principle.UniformFiniteSelection

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

variable {r p : ℕ} {M : Type u} [ExpArith M]

noncomputable def CodedProgram.encode (P : CodedProgram r M) : M :=
  mPair P.length (mPair P.width P.code)

noncomputable def CodedProgram.decode (e : M) : CodedProgram r M :=
  ⟨mUnpair1 e, mUnpair1 (mUnpair2 e), mUnpair2 (mUnpair2 e)⟩

theorem CodedProgram.decode_encode (hI0 : ModelsISigma 0 M ∅) (P : CodedProgram r M) :
    CodedProgram.decode P.encode = P := by
  cases P
  simp [CodedProgram.encode, CodedProgram.decode, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

structure UniformCodedProgram (r p : ℕ) where
  length : UniformBoundedFunction.{u} p
  width : UniformBoundedFunction.{u} p
  code : UniformBoundedFunction.{u} p

namespace UniformCodedProgram

def eval (P : UniformCodedProgram.{u} r p) (v : Fin p → M) : CodedProgram r M :=
  ⟨P.length.eval v, P.width.eval v, P.code.eval v⟩

noncomputable def encoded (P : UniformCodedProgram.{u} r p) : UniformBoundedFunction.{u} p :=
  P.length.pair (P.width.pair P.code)

@[simp] theorem eval_encoded (P : UniformCodedProgram.{u} r p) (v : Fin p → M) :
    P.encoded.eval v = (P.eval v).encode := rfl

noncomputable def symbolsBound (r p : ℕ) : UniformBoundedFunction.{u} p :=
  ((UniformBoundedFunction.const 2).mul (.const r)).exp2

@[simp] theorem eval_symbolsBound (r : ℕ) (v : Fin p → M) :
    (symbolsBound r p).eval v = exp2 (2 * (r : M)) := by
  simp only [symbolsBound, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_mul, UniformBoundedFunction.eval_const, Nat.cast_ofNat]

noncomputable def ofTable (r : ℕ) (F : UniformBoundedFunction.{u} (p + 1))
    (L : UniformBoundedFunction.{u} p) : UniformCodedProgram.{u} r p :=
  let P := OracleCounter.UniformCodedProgram.ofTable r F (L.mul (symbolsBound r p))
  ⟨L, P.width, P.code⟩

theorem ofTable_spec (F : UniformBoundedFunction.{u} (p + 1)) (L : UniformBoundedFunction.{u} p)
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) :
    let P := (ofTable r F L).eval v
    P.length = L.eval v ∧ P.code < exp2 (P.width * (P.length * exp2 (2 * (r : M)))) ∧
      ∀ j < P.length * exp2 (2 * (r : M)),
        seqAt P.width P.code j = F.eval (Fin.snoc v j) := by
  have h := OracleCounter.UniformCodedProgram.ofTable_spec (r := r) F
    (L.mul (symbolsBound r p)) hI0 v
  simpa only [ofTable, eval, OracleCounter.UniformCodedProgram.eval,
    OracleCounter.UniformCodedProgram.ofTable, UniformBoundedFunction.eval_mul,
    eval_symbolsBound] using h

theorem rowIndex_lt (hI0 : ModelsISigma 0 M ∅) (q L : M) (hq : q < L)
    (s : Fin r → Symbol) : CodedProgram.rowIndex q s < L * exp2 (2 * (r : M)) := by
  calc
    CodedProgram.rowIndex q s < q * exp2 (2 * (r : M)) + exp2 (2 * (r : M)) := by
      exact add_lt_add_right (symbolCode_lt hI0 s) _
    _ = (q + 1) * exp2 (2 * (r : M)) := by ring
    _ ≤ L * exp2 (2 * (r : M)) :=
      mul_le_mul_of_nonneg_right (add_one_le_iff.mpr hq) zero_le

theorem ofTable_lookup (F : UniformBoundedFunction.{u} (p + 1)) (L : UniformBoundedFunction.{u} p)
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (q : M) (hq : q < L.eval v)
    (s : Fin r → Symbol) :
    ((ofTable r F L).eval v).lookup q s =
      decodeInstruction (F.eval (Fin.snoc v (CodedProgram.rowIndex q s))) := by
  have h := (ofTable_spec (r := r) F L hI0 v).2.2 (CodedProgram.rowIndex q s)
    (rowIndex_lt hI0 q (L.eval v) hq s)
  have hq' : q < ((ofTable r F L).eval v).length := hq
  rw [CodedProgram.lookup, ite_eq_left hq']
  exact congrArg decodeInstruction h

end UniformCodedProgram

noncomputable def encodeInstructionFunction {p r : ℕ}
    (cmd : Instruction (UniformBoundedFunction.{u} p) r) : UniformBoundedFunction.{u} p :=
  match cmd with
  | .halt => (UniformBoundedFunction.const 0).pair (.const 0)
  | .go q => (UniformBoundedFunction.const 1).pair q
  | .query i q q0 => (UniformBoundedFunction.const 2).pair
      ((UniformBoundedFunction.const i.val).pair (q.pair q0))
  | .write i b .right q => (UniformBoundedFunction.const 3).pair
      ((UniformBoundedFunction.const i.val).pair ((UniformBoundedFunction.const b.val).pair q))
  | .write i b .left q => (UniformBoundedFunction.const 4).pair
      ((UniformBoundedFunction.const i.val).pair ((UniformBoundedFunction.const b.val).pair q))
  | .write i b .stay q => (UniformBoundedFunction.const 5).pair
      ((UniformBoundedFunction.const i.val).pair ((UniformBoundedFunction.const b.val).pair q))

@[simp] theorem eval_encodeInstructionFunction {p r : ℕ}
    (cmd : Instruction (UniformBoundedFunction.{u} p) r) (v : Fin p → M) :
    (encodeInstructionFunction cmd).eval v =
      encodeInstruction (cmd.mapControls (fun F ↦ F.eval v)) := by
  cases cmd with
  | halt => simp [encodeInstructionFunction, encodeInstruction, Instruction.mapControls]
  | go q => simp [encodeInstructionFunction, encodeInstruction, Instruction.mapControls]
  | query i q q0 => simp [encodeInstructionFunction, encodeInstruction, Instruction.mapControls]
  | write i b d q => cases d <;>
      simp [encodeInstructionFunction, encodeInstruction, Instruction.mapControls]

end Pigeonhole_Principle.OracleMultitape
