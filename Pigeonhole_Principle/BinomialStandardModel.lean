module

public import Pigeonhole_Principle.BinomialCoding
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem binomialM_natCast (hI0 : ModelsISigma 0 M ∅) (n k : ℕ) :
    binomialM (n : M) (k : M) = (n.choose k : M) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one] using
        binomialM_zero_right hI0 (0 : M)
    | succ k =>
      rw [Nat.choose_zero_succ, Nat.cast_zero]
      exact binomialM_eq_zero_of_lt hI0 (Nat.cast_pos.mpr (Nat.succ_pos k))
  | succ n ih =>
    cases k with
    | zero => simpa only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one] using
        binomialM_zero_right hI0 ((n + 1 : ℕ) : M)
    | succ k =>
      rw [Nat.choose_succ_succ]
      simp only [Nat.cast_succ, Nat.cast_add]
      rw [binomialM_succ_succ hI0, ← Nat.cast_succ, ih, ih, add_comm]

theorem binomialM_nat_eq_choose (n k : ℕ) : binomialM n k = n.choose k := by
  exact binomialM_natCast (modelsISigma_nat 0 ∅) n k

end Pigeonhole_Principle
