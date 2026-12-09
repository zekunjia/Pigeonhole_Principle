module

public import Pigeonhole_Principle.OracleMultitapeTape

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

@[ext] structure Configuration (Q : Type*) (r : ℕ) (M : Type*) where
  state : Q
  tapes : Fin r → Tape M

inductive Instruction (Q : Type*) (r : ℕ) where
  | write (tape : Fin r) (symbol : Symbol) (direction : Direction) (next : Q)
  | query (tape : Fin r) (yes no : Q)
  | go (next : Q)
  | halt
  deriving DecidableEq

abbrev Program (Q : Type*) (r : ℕ) := Q → (Fin r → Symbol) → Instruction Q r

variable {Q : Type*} {r : ℕ} {M : Type*} [ExpArith M]

noncomputable def execute (Z : Set M) (a : Instruction Q r)
    (c : Configuration Q r M) : Configuration Q r M := by
  classical
  exact match a with
  | .write i b d q => ⟨q, Function.update c.tapes i ((c.tapes i).act b d)⟩
  | .query i yes no => ⟨if Query Z (c.tapes i) then yes else no, c.tapes⟩
  | .go q => ⟨q, c.tapes⟩
  | .halt => c

noncomputable def next (Z : Set M) (P : Program Q r)
    (c : Configuration Q r M) : Configuration Q r M :=
  execute Z (P c.state (fun i ↦ (c.tapes i).readSymbol)) c

def Step (Z : Set M) (P : Program Q r)
    (c d : Configuration Q r M) : Prop := d = next Z P c

@[simp] theorem execute_write (Z : Set M) (i : Fin r) (b : Symbol) (d : Direction)
    (q : Q) (c : Configuration Q r M) :
    execute Z (.write i b d q) c = ⟨q, Function.update c.tapes i ((c.tapes i).act b d)⟩ := rfl

open Classical in
@[simp] theorem execute_query (Z : Set M) (i : Fin r) (yes no : Q)
    (c : Configuration Q r M) : execute Z (.query i yes no) c =
      ⟨if Query Z (c.tapes i) then yes else no, c.tapes⟩ := rfl

@[simp] theorem execute_go (Z : Set M) (q : Q) (c : Configuration Q r M) :
    execute Z (.go q) c = ⟨q, c.tapes⟩ := rfl

@[simp] theorem execute_halt (Z : Set M) (c : Configuration Q r M) :
    execute Z .halt c = c := rfl

theorem Step.deterministic {Z : Set M} {P : Program Q r}
    {c d e : Configuration Q r M} (h : Step Z P c d) (h' : Step Z P c e) : d = e :=
  h.trans h'.symm

noncomputable def registerTapes (v : Fin r → M) : Fin r → Tape M := fun i ↦ unary (v i)

theorem registerTapes_update (v : Fin r → M) (i : Fin r) (x : M) :
    registerTapes (Function.update v i x) = Function.update (registerTapes v) i (unary x) := by
  classical
  funext j
  by_cases h : j = i <;> simp [registerTapes, h]

end Pigeonhole_Principle.OracleMultitape
