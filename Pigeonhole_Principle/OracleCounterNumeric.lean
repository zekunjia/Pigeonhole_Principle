module

public import Pigeonhole_Principle.OracleCounterMachine
public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

inductive Instruction (Q : Type*) (r : ℕ) where
  | halt
  | inc (register : Fin r) (next : Q)
  | dec (register : Fin r) (nonzero zero : Q)
  | query (register : Fin r) (yes no : Q)

def Instruction.mapControls {Q R : Type*} {r : ℕ} (f : Q → R) : Instruction Q r → Instruction R r
  | .halt => .halt
  | .inc i q => .inc i (f q)
  | .dec i q q0 => .dec i (f q) (f q0)
  | .query i q q0 => .query i (f q) (f q0)

@[ext] structure NumericConfiguration (r : ℕ) (M : Type*) where
  pc : M
  registers : Fin r → M

structure CodedProgram (r : ℕ) (M : Type*) where
  length : M
  width : M
  code : M

variable {r n : ℕ} {M : Type*} [ExpArith M]

noncomputable def executeNumeric (Z : Set M) (cmd : Instruction M r)
    (c : NumericConfiguration r M) : NumericConfiguration r M := by
  classical
  exact match cmd with
  | .halt => ⟨0, c.registers⟩
  | .inc i q => ⟨q, Function.update c.registers i (c.registers i + 1)⟩
  | .dec i q q0 => if c.registers i = 0 then ⟨q0, c.registers⟩
      else ⟨q, Function.update c.registers i (subM (c.registers i) 1)⟩
  | .query i qyes qno => ⟨if c.registers i ∈ Z then qyes else qno, c.registers⟩

noncomputable def encodeInstruction : Instruction M r → M
  | .halt => mPair 0 (mPair 0 (mPair 0 0))
  | .inc i q => mPair 1 (mPair (i.val : M) (mPair q 0))
  | .dec i q q0 => mPair 2 (mPair (i.val : M) (mPair q q0))
  | .query i q q0 => mPair 3 (mPair (i.val : M) (mPair q q0))

noncomputable def decodeInstruction (a : M) : Instruction M r := by
  classical
  let tag := mUnpair1 a
  let reg := mUnpair1 (mUnpair2 a)
  let q := mUnpair1 (mUnpair2 (mUnpair2 a))
  let q0 := mUnpair2 (mUnpair2 (mUnpair2 a))
  exact if h : ∃ i : Fin r, (i.val : M) = reg then
    if tag = 1 then .inc h.choose q
    else if tag = 2 then .dec h.choose q q0
    else if tag = 3 then .query h.choose q q0
    else .halt
  else .halt

theorem decode_encodeInstruction (hI0 : ModelsISigma 0 M ∅) (cmd : Instruction M r) :
    decodeInstruction (encodeInstruction cmd) = cmd := by
  classical
  cases cmd with
  | halt =>
      simp only [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      split <;> simp
  | inc i q =>
      have hi : ∃ j : Fin r, (j.val : M) = (i.val : M) := ⟨i, rfl⟩
      have he : hi.choose = i := Fin.ext (Nat.cast_injective hi.choose_spec)
      simp only [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      rw [dite_eq_left hi]
      simp only [he]
      norm_num
  | dec i q q0 =>
      have hi : ∃ j : Fin r, (j.val : M) = (i.val : M) := ⟨i, rfl⟩
      have he : hi.choose = i := Fin.ext (Nat.cast_injective hi.choose_spec)
      simp only [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      rw [dite_eq_left hi]
      simp only [he]
      norm_num
  | query i q q0 =>
      have hi : ∃ j : Fin r, (j.val : M) = (i.val : M) := ⟨i, rfl⟩
      have he : hi.choose = i := Fin.ext (Nat.cast_injective hi.choose_spec)
      simp only [encodeInstruction, decodeInstruction, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      rw [dite_eq_left hi]
      simp only [he]
      norm_num

noncomputable def CodedProgram.lookup (P : CodedProgram r M) (pc : M) : Instruction M r :=
  if 0 < pc ∧ pc ≤ P.length then decodeInstruction (seqAt P.width P.code (subM pc 1)) else .halt

noncomputable def nextNumeric (Z : Set M) (P : CodedProgram r M)
    (c : NumericConfiguration r M) : NumericConfiguration r M :=
  if c.pc = 0 then c else executeNumeric Z (P.lookup c.pc) c

def NumericStep (Z : Set M) (P : CodedProgram r M)
    (c d : NumericConfiguration r M) : Prop := d = nextNumeric Z P c

@[simp] theorem nextNumeric_zero (Z : Set M) (P : CodedProgram r M) (v : Fin r → M) :
    nextNumeric Z P ⟨0, v⟩ = ⟨0, v⟩ := by simp [nextNumeric]

theorem nextNumeric_of_ne_zero (Z : Set M) (P : CodedProgram r M)
    (c : NumericConfiguration r M) (hc : c.pc ≠ 0) :
    nextNumeric Z P c = executeNumeric Z (P.lookup c.pc) c := by simp [nextNumeric, hc]

theorem CodedProgram.lookup_of_entry (hI0 : ModelsISigma 0 M ∅)
    (P : CodedProgram r M) (pc : M) (hp : 0 < pc) (hpn : pc ≤ P.length)
    (cmd : Instruction M r) (hentry : seqAt P.width P.code (subM pc 1) = encodeInstruction cmd) :
    P.lookup pc = cmd := by
  simp [CodedProgram.lookup, hp, hpn, hentry, decode_encodeInstruction hI0]

noncomputable def encodeNumeric (c : NumericConfiguration r M) : M :=
  mPair c.pc (encodeRegisters c.registers)

theorem encodeNumeric_injective (hI0 : ModelsISigma 0 M ∅) :
    Function.Injective (encodeNumeric : NumericConfiguration r M → M) := by
  intro c d h
  apply NumericConfiguration.ext
  · have hpc := congrArg mUnpair1 h
    simpa only [encodeNumeric, mUnpair1_mPair hI0] using hpc
  · have hregs := congrArg (registers (r := r)) h
    funext i
    have hi := congrFun hregs i
    simpa only [registers, encodeNumeric, mUnpair2_mPair hI0, registerAt_encodeRegisters hI0] using hi

def Command.toNumeric (cmd : Command r n) : Instruction M r :=
  match cmd with
  | .inc i q => .inc i (q.val : M)
  | .dec i q q0 => .dec i (q.val : M) (q0.val : M)
  | .query i q q0 => .query i (q.val : M) (q0.val : M)

def Configuration.toNumeric (c : Configuration r n M) : NumericConfiguration r M :=
  ⟨(c.pc.val : M), c.registers⟩

theorem execute_toNumeric (Z : Set M) (cmd : Command r n) (c : Configuration r n M) :
    executeNumeric Z cmd.toNumeric c.toNumeric = (execute Z cmd c).toNumeric := by
  classical
  cases cmd with
  | inc i q => rfl
  | dec i q q0 =>
      by_cases h : c.registers i = 0 <;>
        simp [Command.toNumeric, executeNumeric, execute, Configuration.toNumeric, h]
  | query i q q0 =>
      by_cases h : c.registers i ∈ Z <;>
        simp [Command.toNumeric, executeNumeric, execute, Configuration.toNumeric, h]

end Pigeonhole_Principle.OracleCounter
