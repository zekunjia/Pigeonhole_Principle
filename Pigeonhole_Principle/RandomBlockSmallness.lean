module

public import Pigeonhole_Principle.InternalExponentialBounds

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem succ_pow_lt_exp2_of_nonstandard (hI0 : ModelsISigma 0 M ∅)
    {c : M} (hc : ∀ n : ℕ, (n : M) < c) (n : ℕ) :
    (c + 1) ^ n < exp2 c := by
  have hc0 : 0 < c := by simpa only [Nat.cast_zero] using hc 0
  cases n with
  | zero =>
    have hc1 : 1 < c := by simpa only [Nat.cast_one] using hc 1
    simpa only [pow_zero] using lt_trans hc1 (lt_exp2 c)
  | succ n =>
    have hc3 : (3 : M) ^ (n + 1) ≤ c := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hc (3 ^ (n + 1))).le
    have hc2 : (2 : M) < c := by simpa only [Nat.cast_ofNat] using hc 2
    calc
      (c + 1) ^ (n + 1) ≤ 2 * c ^ (n + 1) := polynomial_succ_le_double n hc3
      _ < c * c ^ (n + 1) := mul_lt_mul_of_pos_right hc2 (pow_pos hc0 _)
      _ = c ^ (n + 2) := by rw [pow_succ c (n + 1), mul_comm]
      _ ≤ exp2 c := pow_le_exp2_of_nonstandard hI0 hc (n + 2)

def PolynomialMass (c D z : M) : Prop := ∃ n : ℕ, D ≤ (c + 1) ^ n * z

theorem polynomialMass_pos {c D z : M} (hD : 0 < D) (hz : PolynomialMass c D z) :
    0 < z := by
  obtain ⟨n, hn⟩ := hz
  by_contra h
  have he : z = 0 := le_antisymm (not_lt.mp h) zero_le
  rw [he, mul_zero] at hn
  exact not_le_of_gt hD hn

theorem not_polynomialMass_of_dyadic_bound (hI0 : ModelsISigma 0 M ∅)
    {c D z : M} (hc : ∀ n : ℕ, (n : M) < c)
    (hD : 0 < D) (hsmall : exp2 c * z ≤ D) : ¬ PolynomialMass c D z := by
  intro hz
  have hz0 := polynomialMass_pos hD hz
  obtain ⟨n, hn⟩ := hz
  have hg : (c + 1) ^ n * z < exp2 c * z :=
    mul_lt_mul_of_pos_right (succ_pow_lt_exp2_of_nonstandard hI0 hc n) hz0
  exact not_lt_of_ge hsmall (lt_of_le_of_lt hn hg)

end Pigeonhole_Principle.RandomBlock
