module

public import Pigeonhole_Principle.OracleTuringSegments

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

inductive Command (r n : ℕ) where
  | inc (register : Fin r) (next : Fin (n + 1))
  | dec (register : Fin r) (nonzero zero : Fin (n + 1))
  | query (register : Fin r) (yes no : Fin (n + 1))
  deriving DecidableEq

abbrev Program (r n : ℕ) := Fin n → Command r n

@[ext] structure Configuration (r n : ℕ) (M : Type*) where
  pc : Fin (n + 1)
  registers : Fin r → M

variable {r n : ℕ} {M : Type*} [ExpArith M]

noncomputable def execute (Z : Set M) (cmd : Command r n)
    (c : Configuration r n M) : Configuration r n M := by
  classical
  exact match cmd with
  | .inc i q => ⟨q, Function.update c.registers i (c.registers i + 1)⟩
  | .dec i q q0 => if c.registers i = 0 then ⟨q0, c.registers⟩
      else ⟨q, Function.update c.registers i (subM (c.registers i) 1)⟩
  | .query i qyes qno => ⟨if c.registers i ∈ Z then qyes else qno, c.registers⟩

noncomputable def next (Z : Set M) (P : Program r n)
    (c : Configuration r n M) : Configuration r n M :=
  Fin.cases c (fun q ↦ execute Z (P q) c) c.pc

def Step (Z : Set M) (P : Program r n) (c d : Configuration r n M) : Prop :=
  d = next Z P c

@[simp] theorem next_zero (Z : Set M) (P : Program r n) (v : Fin r → M) :
    next Z P ⟨0, v⟩ = ⟨0, v⟩ := rfl

@[simp] theorem next_succ (Z : Set M) (P : Program r n) (q : Fin n) (v : Fin r → M) :
    next Z P ⟨q.succ, v⟩ = execute Z (P q) ⟨q.succ, v⟩ := rfl

@[simp] theorem execute_inc (Z : Set M) (i : Fin r) (q : Fin (n + 1))
    (c : Configuration r n M) :
    execute Z (.inc i q) c = ⟨q, Function.update c.registers i (c.registers i + 1)⟩ := rfl

open Classical in
@[simp] theorem execute_dec (Z : Set M) (i : Fin r) (q q0 : Fin (n + 1))
    (c : Configuration r n M) : execute Z (.dec i q q0) c =
      if c.registers i = 0 then ⟨q0, c.registers⟩
      else ⟨q, Function.update c.registers i (subM (c.registers i) 1)⟩ := rfl

open Classical in
@[simp] theorem execute_query (Z : Set M) (i : Fin r) (qyes qno : Fin (n + 1))
    (c : Configuration r n M) : execute Z (.query i qyes qno) c =
      ⟨if c.registers i ∈ Z then qyes else qno, c.registers⟩ := rfl

theorem Step.deterministic {Z : Set M} {P : Program r n}
    {c d d' : Configuration r n M} (h : Step Z P c d) (h' : Step Z P c d') : d = d' :=
  h.trans h'.symm

noncomputable def encodeRegisters : {r : ℕ} → (Fin r → M) → M
  | 0, _ => 0
  | r + 1, v => mPair (v 0) (encodeRegisters (fun i : Fin r ↦ v i.succ))

noncomputable def registerAt : {r : ℕ} → Fin r → M → M
  | r + 1, i, x => Fin.cases (mUnpair1 x) (fun j : Fin r ↦ registerAt j (mUnpair2 x)) i

noncomputable def encode (c : Configuration r n M) : M :=
  mPair (c.pc.val : M) (encodeRegisters c.registers)

noncomputable def registers (x : M) : Fin r → M := fun i ↦ registerAt i (mUnpair2 x)

@[simp] theorem registerAt_encodeRegisters (hI0 : ModelsISigma 0 M ∅)
    (v : Fin r → M) (i : Fin r) : registerAt i (encodeRegisters v) = v i := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => simp [registerAt, encodeRegisters, mUnpair1_mPair hI0]
    | succ j => simp [registerAt, encodeRegisters, mUnpair2_mPair hI0, ih]

@[simp] theorem registers_encode (hI0 : ModelsISigma 0 M ∅)
    (c : Configuration r n M) : registers (encode c) = c.registers := by
  funext i
  simp [registers, encode, mUnpair2_mPair hI0, registerAt_encodeRegisters hI0]

theorem encode_injective (hI0 : ModelsISigma 0 M ∅) :
    Function.Injective (encode : Configuration r n M → M) := by
  intro c d h
  apply Configuration.ext
  · have hpc := congrArg mUnpair1 h
    simp only [encode, mUnpair1_mPair hI0] at hpc
    exact Fin.ext (Nat.cast_injective hpc)
  · have hregs := congrArg (registers (r := r)) h
    simpa only [registers_encode hI0] using hregs

def EncodedStep (Z : Set M) (P : Program r n) (a b : M) : Prop :=
  ∃ c : Configuration r n M, encode c = a ∧ encode (next Z P c) = b

@[simp] theorem encodedStep_encode (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : Program r n) (c d : Configuration r n M) :
    EncodedStep Z P (encode c) (encode d) ↔ Step Z P c d := by
  constructor
  · rintro ⟨c', hc', hd⟩
    have hcc := encode_injective hI0 hc'
    subst c'
    exact (encode_injective hI0 hd).symm
  · intro h
    exact ⟨c, rfl, congrArg encode h.symm⟩

end Pigeonhole_Principle.OracleCounter
