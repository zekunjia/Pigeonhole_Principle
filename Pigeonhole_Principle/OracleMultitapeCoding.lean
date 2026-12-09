module

public import Pigeonhole_Principle.OracleMultitapeCounter
public import Pigeonhole_Principle.OracleCounterSyntax
public import Pigeonhole_Principle.TupleCoding
public import Pigeonhole_Principle.CodedOraclePaths

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

variable {r : ℕ} {M : Type*} [ExpArith M]

def Instruction.mapControls {Q R : Type*} (f : Q → R) : Instruction Q r → Instruction R r
  | .write i b d q => .write i b d (f q)
  | .query i q q0 => .query i (f q) (f q0)
  | .go q => .go (f q)
  | .halt => .halt

def Configuration.mapControl {Q R : Type*} (f : Q → R)
    (c : Configuration Q r M) : Configuration R r M := ⟨f c.state, c.tapes⟩

theorem execute_mapControls {Q R : Type*} (f : Q → R) (Z : Set M)
    (a : Instruction Q r) (c : Configuration Q r M) :
    execute Z (a.mapControls f) (c.mapControl f) = (execute Z a c).mapControl f := by
  classical
  cases a with
  | write i b d q => rfl
  | go q => rfl
  | halt => rfl
  | query i q q0 =>
      by_cases h : Query Z (c.tapes i) <;>
        simp [Instruction.mapControls, Configuration.mapControl, execute, h]

noncomputable def encodeTapes (v : Fin r → Tape M) : M :=
  OracleCounter.encodeRegisters (fun i ↦ mPair (v i).left (v i).right)

noncomputable def decodeTapes (a : M) : Fin r → Tape M := fun i ↦
  ⟨mUnpair1 (OracleCounter.registerAt i a), mUnpair2 (OracleCounter.registerAt i a)⟩

noncomputable def encode (c : Configuration M r M) : M := mPair c.state (encodeTapes c.tapes)

noncomputable def decode (a : M) : Configuration M r M := ⟨mUnpair1 a, decodeTapes (mUnpair2 a)⟩

@[simp] theorem decodeTapes_encodeTapes (hI0 : ModelsISigma 0 M ∅) (v : Fin r → Tape M) :
    decodeTapes (encodeTapes v) = v := by
  funext i
  apply Tape.ext <;> simp [decodeTapes, encodeTapes,
    OracleCounter.registerAt_encodeRegisters hI0, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

@[simp] theorem decode_encode (hI0 : ModelsISigma 0 M ∅) (c : Configuration M r M) :
    decode (encode c) = c := by
  apply Configuration.ext <;>
    simp [decode, encode, mUnpair1_mPair hI0, mUnpair2_mPair hI0, decodeTapes_encodeTapes hI0]

theorem encode_injective (hI0 : ModelsISigma 0 M ∅) :
    Function.Injective (encode : Configuration M r M → M) := by
  intro c d h
  have he := congrArg (decode (r := r)) h
  simpa only [decode_encode hI0] using he

noncomputable def encodeInstruction : Instruction M r → M
  | .halt => mPair 0 0
  | .go q => mPair 1 q
  | .query i q q0 => mPair 2 (mPair (i.val : M) (mPair q q0))
  | .write i b .right q => mPair 3 (mPair (i.val : M) (mPair (b.val : M) q))
  | .write i b .left q => mPair 4 (mPair (i.val : M) (mPair (b.val : M) q))
  | .write i b .stay q => mPair 5 (mPair (i.val : M) (mPair (b.val : M) q))

noncomputable def decodeInstruction (a : M) : Instruction M r := by
  classical
  let tag := mUnpair1 a
  let payload := mUnpair2 a
  let reg := mUnpair1 payload
  let val := mUnpair1 (mUnpair2 payload)
  let dest := mUnpair2 (mUnpair2 payload)
  exact if tag = 1 then .go payload else
    if h : ∃ i : Fin r, (i.val : M) = reg then
      if tag = 2 then .query h.choose val dest else
      if hb : ∃ b : Symbol, (b.val : M) = val then
        if tag = 3 then .write h.choose hb.choose .right dest else
        if tag = 4 then .write h.choose hb.choose .left dest else
        if tag = 5 then .write h.choose hb.choose .stay dest else .halt
      else .halt
    else .halt

theorem decode_encodeInstruction (hI0 : ModelsISigma 0 M ∅) (cmd : Instruction M r) :
    decodeInstruction (encodeInstruction cmd) = cmd := by
  classical
  cases cmd with
  | halt =>
      simp only [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      norm_num
  | go q =>
      simp [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  | query i q q0 =>
      have hi : ∃ j : Fin r, (j.val : M) = (i.val : M) := ⟨i, rfl⟩
      have he : hi.choose = i := Fin.ext (Nat.cast_injective hi.choose_spec)
      simp only [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      rw [ite_eq_right (by norm_num : (2 : M) ≠ 1), dite_eq_left hi]
      simp only [he, ite_true]
  | write i b d q =>
      have hi : ∃ j : Fin r, (j.val : M) = (i.val : M) := ⟨i, rfl⟩
      have he : hi.choose = i := Fin.ext (Nat.cast_injective hi.choose_spec)
      have hb : ∃ a : Symbol, (a.val : M) = (b.val : M) := ⟨b, rfl⟩
      have hbe : hb.choose = b := Fin.ext (Nat.cast_injective hb.choose_spec)
      cases d <;>
        simp only [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      all_goals
        rw [dite_eq_left hi, dite_eq_left hb]
        simp only [he, hbe]
        norm_num

noncomputable def symbolCode (s : Fin r → Symbol) : M := tupleCode 2 (fun i ↦ (s i).val)

noncomputable def decodeSymbols (a : M) : Fin r → Symbol :=
  fun i ↦ symbolOf (seqAt 2 a (i.val : M))

theorem symbolCode_lt (hI0 : ModelsISigma 0 M ∅) (s : Fin r → Symbol) :
    symbolCode (M := M) s < exp2 (2 * (r : M)) := by
  apply tupleCode_lt hI0
  intro i
  rw [show exp2 (2 : M) = 4 by
    rw [show (2 : M) = 1 + 1 by ring, exp2_add, exp2_one]; norm_num]
  exact natCast_strictMono (s i).isLt

theorem decodeSymbols_symbolCode (hI0 : ModelsISigma 0 M ∅) (s : Fin r → Symbol) :
    decodeSymbols (symbolCode (M := M) s) = s := by
  have hb (i : Fin r) : ((s i).val : M) < exp2 2 := by
    rw [show exp2 (2 : M) = 4 by
      rw [show (2 : M) = 1 + 1 by ring, exp2_add, exp2_one]; norm_num]
    exact natCast_strictMono (s i).isLt
  funext i
  simp only [decodeSymbols, symbolCode, seqAt_tupleCode hI0 2 _ hb]
  generalize s i = b
  fin_cases b <;> norm_num [symbolOf]

structure CodedProgram (r : ℕ) (M : Type*) where
  length : M
  width : M
  code : M

noncomputable def CodedProgram.rowIndex (q : M) (s : Fin r → Symbol) : M :=
  q * exp2 (2 * (r : M)) + symbolCode s

noncomputable def CodedProgram.lookup (P : CodedProgram r M) : Program M r :=
  fun q s ↦ if q < P.length then
    decodeInstruction (seqAt P.width P.code (CodedProgram.rowIndex q s)) else .halt

theorem CodedProgram.lookup_of_entry (hI0 : ModelsISigma 0 M ∅)
    (P : CodedProgram r M) (q : M) (hq : q < P.length) (s : Fin r → Symbol)
    (cmd : Instruction M r)
    (hentry : seqAt P.width P.code (CodedProgram.rowIndex q s) = encodeInstruction cmd) :
    P.lookup q s = cmd := by
  simp only [CodedProgram.lookup, hq, ite_true, hentry, decode_encodeInstruction hI0]

def EncodedStep (Z : Set M) (P : CodedProgram r M) (a b : M) : Prop :=
  encode (decode (r := r) a) = a ∧ encode (next Z P.lookup (decode (r := r) a)) = b

theorem encodedStep_encode (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : CodedProgram r M) (a b : Configuration M r M) :
    EncodedStep Z P (encode a) (encode b) ↔ Step Z P.lookup a b := by
  simp only [EncodedStep, decode_encode hI0, true_and, Step]
  exact ⟨fun h ↦ (encode_injective hI0 h).symm, fun h ↦ congrArg encode h.symm⟩

end Pigeonhole_Principle.OracleMultitape
