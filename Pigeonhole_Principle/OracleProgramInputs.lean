module

public import Pigeonhole_Principle.OracleBoundedDeciders

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def unpackInputs : (q : ℕ) → M → Fin q → M
  | 0, _ => Fin.elim0
  | 1, x => fun _ ↦ x
  | n + 2, x => Fin.cons (mUnpair1 x) (unpackInputs (n + 1) (mUnpair2 x))

theorem pack_unpackInputs (hI0 : ModelsISigma 0 M ∅) (q : ℕ) (hq : 0 < q) (x : M) :
    packInputs (unpackInputs q x) = x := by
  induction q generalizing x with
  | zero => exact (Nat.lt_irrefl 0 hq).elim
  | succ q ih =>
    cases q with
    | zero => rfl
    | succ n =>
      change mPair (mUnpair1 x) (packInputs (unpackInputs (n + 1) (mUnpair2 x))) = x
      rw [ih (Nat.zero_lt_succ _) (mUnpair2 x), mPair_mUnpair hI0]

def Total (e : M) (Z : Set M) : Prop := ∀ x : M, ∃ y : M, Computes Z e x y

theorem total_of_packed {Z : Set M} (hI0 : ModelsISigma 0 M ∅) {e : M}
    (q : ℕ) (hq : 0 < q) (h : ∀ v : Fin q → M, ∃ y : M, Computes Z e (packInputs v) y) :
    Total e Z := by
  intro x
  simpa only [pack_unpackInputs hI0 q hq x] using h (unpackInputs q x)

end Pigeonhole_Principle.OracleProgram
