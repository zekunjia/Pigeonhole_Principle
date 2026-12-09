module

public import Pigeonhole_Principle.InternalTowers
public import Pigeonhole_Principle.Hypergraph

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem TermDefinable.powNat {m : ℕ} {f : (Fin m → M) → M}
    (hf : TermDefinable f) (n : ℕ) : TermDefinable (fun v ↦ f v ^ n) := by
  induction n with
  | zero => exact (TermDefinable.const 1).congr (fun _ ↦ (pow_zero _).symm)
  | succ n ih => exact (ih.mul hf).congr (fun _ ↦ (pow_succ _ _).symm)

theorem exp2_natCast (n : ℕ) : exp2 (n : M) = ((2 ^ n : ℕ) : M) := by
  induction n with
  | zero => simp only [Nat.cast_zero, exp2_zero, pow_zero, Nat.cast_one]
  | succ n ih =>
    rw [Nat.cast_add_one, exp2_succ_eq_two_mul, ih, pow_succ, Nat.cast_mul]
    norm_num [mul_comm]

theorem polynomial_succ_le (n : ℕ) {x : M} (hx : 1 ≤ x) :
    (x + 1) ^ (n + 1) ≤ x ^ (n + 1) + 3 ^ (n + 1) * x ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : x ^ n ≤ x ^ (n + 1) := pow_le_pow_right' hx (Nat.le_succ n)
    have hc : (1 : M) ≤ 3 ^ (n + 1) := one_le_pow_of_one_le' (by norm_num) _
    calc
      (x + 1) ^ (n + 1 + 1) = (x + 1) ^ (n + 1) * (x + 1) := pow_succ _ _
      _ ≤ (x ^ (n + 1) + 3 ^ (n + 1) * x ^ n) * (x + 1) :=
        mul_le_mul_of_nonneg_right ih zero_le
      _ = x ^ (n + 1 + 1) + (3 ^ (n + 1) + 1) * x ^ (n + 1) +
          3 ^ (n + 1) * x ^ n := by rw [pow_succ x (n + 1), pow_succ x n]; ring
      _ ≤ x ^ (n + 1 + 1) + (3 ^ (n + 1) + 1) * x ^ (n + 1) +
          3 ^ (n + 1) * x ^ (n + 1) := by gcongr
      _ ≤ x ^ (n + 1 + 1) + 3 ^ (n + 1 + 1) * x ^ (n + 1) := by
        have hh : 3 ^ (n + 1) + 1 + 3 ^ (n + 1) ≤ (3 : M) ^ (n + 1) * 3 := by
          calc
            _ ≤ 3 ^ (n + 1) + 3 ^ (n + 1) + (3 : M) ^ (n + 1) := by gcongr
            _ = _ := by ring
        calc
          _ = x ^ (n + 1 + 1) +
              (3 ^ (n + 1) + 1 + 3 ^ (n + 1)) * x ^ (n + 1) := by ring
          _ ≤ x ^ (n + 1 + 1) + (3 ^ (n + 1) * 3) * x ^ (n + 1) := by gcongr
          _ = _ := by rw [pow_succ (3 : M) (n + 1)]

theorem polynomial_succ_le_double (n : ℕ) {x : M}
    (hx : (3 : M) ^ (n + 1) ≤ x) :
    (x + 1) ^ (n + 1) ≤ 2 * x ^ (n + 1) := by
  have hx1 : 1 ≤ x := (one_le_pow_of_one_le' (by norm_num : (1 : M) ≤ 3) _).trans hx
  calc
    (x + 1) ^ (n + 1) ≤ x ^ (n + 1) + 3 ^ (n + 1) * x ^ n :=
      polynomial_succ_le n hx1
    _ ≤ x ^ (n + 1) + x * x ^ n := by gcongr
    _ = 2 * x ^ (n + 1) := by rw [pow_succ]; ring

private theorem polynomial_threshold_nat (n : ℕ) :
    2 * (n + 2) * n ≤ 4 ^ (n + 2) ∧ 2 * n + 4 ≤ 4 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

private theorem polynomial_threshold_base (n : ℕ) :
    (4 ^ (n + 2) : ℕ) ^ n ≤ 2 ^ (4 ^ (n + 2)) := by
  have h := (polynomial_threshold_nat n).1
  calc
    (4 ^ (n + 2)) ^ n = 2 ^ (2 * (n + 2) * n) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      rw [mul_assoc]
    _ ≤ 2 ^ (4 ^ (n + 2)) := pow_le_pow_right' (by omega) h

theorem pow_le_exp2_of_threshold (hI0 : ModelsISigma 0 M ∅) (n : ℕ)
    {x : M} (hx : ((4 ^ (n + 2) : ℕ) : M) ≤ x) : x ^ n ≤ exp2 x := by
  let K : M := ((4 ^ (n + 2) : ℕ) : M)
  have hKpos : 0 < K := by
    simpa only [Nat.cast_zero] using (show ((0 : ℕ) : M) < K from natCast_strictMono
      (pow_pos (by omega : 0 < (4 : ℕ)) (n + 2)))
  have hKbase : K ^ n ≤ exp2 K := by
    rw [exp2_natCast]
    simpa only [K, Nat.cast_pow] using natCast_strictMono.monotone (polynomial_threshold_base n)
  have hKpoly : (3 : M) ^ n ≤ K := by
    have h : (3 : ℕ) ^ n ≤ 4 ^ (n + 2) :=
      (pow_le_pow_left' (by omega : (3 : ℕ) ≤ 4) n).trans
        (pow_le_pow_right' (by omega) (by omega : n ≤ n + 2))
    simpa only [K, Nat.cast_pow, Nat.cast_ofNat] using
      (natCast_strictMono (M := M)).monotone h
  have hP : Delta0Definable (fun v : Fin 1 → M ↦ K ≤ v 0 → v 0 ^ n ≤ exp2 (v 0)) :=
    ((Delta0Function.const K).le (.var 0)).imp
      (((TermDefinable.var 0).powNat n).delta0Function.le (Delta0Function.var 0).exp2)
  apply hP.induction hI0 (fun h ↦ (not_le_of_gt hKpos h).elim) _ x hx
  intro y ih hy
  change K ≤ y → y ^ n ≤ exp2 y at ih
  change K ≤ y + 1 at hy
  change (y + 1) ^ n ≤ exp2 (y + 1)
  by_cases hKy : K ≤ y
  · cases n with
    | zero => simpa only [pow_zero, zero_add] using (add_one_le_iff.mpr (exp2_pos (y + 1)))
    | succ n =>
      calc
        (y + 1) ^ (n + 1) ≤ 2 * y ^ (n + 1) :=
          polynomial_succ_le_double n (hKpoly.trans hKy)
        _ ≤ 2 * exp2 y := mul_le_mul_of_nonneg_left (ih hKy) zero_le
        _ = exp2 (y + 1) := (exp2_succ_eq_two_mul y).symm
  · have he : y + 1 = K := le_antisymm (add_one_le_iff.mpr (lt_of_not_ge hKy)) hy
    simpa only [he] using hKbase

theorem pow_le_exp2_of_nonstandard (hI0 : ModelsISigma 0 M ∅) {x : M}
    (hx : ∀ m : ℕ, (m : M) < x) (n : ℕ) : x ^ n ≤ exp2 x :=
  pow_le_exp2_of_threshold hI0 n (hx _).le

theorem nat_mul_pow_le_exp2_of_nonstandard (hI0 : ModelsISigma 0 M ∅) {x : M}
    (hx : ∀ m : ℕ, (m : M) < x) (c n : ℕ) : (c : M) * x ^ n ≤ exp2 x := by
  calc
    (c : M) * x ^ n ≤ x * x ^ n := mul_le_mul_of_nonneg_right (hx c).le zero_le
    _ = x ^ (n + 1) := by rw [pow_succ, mul_comm]
    _ ≤ exp2 x := pow_le_exp2_of_nonstandard hI0 hx (n + 1)

end Pigeonhole_Principle
