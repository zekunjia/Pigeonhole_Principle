module

public import Pigeonhole_Principle.InternalPowerDecay
public import Pigeonhole_Principle.InternalExponentialBounds

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem table_polynomial_lt_exp2 (hI0 : ModelsISigma 0 M ∅)
    {y : M} (hy : ∀ n : ℕ, (n : M) < y) (n : ℕ) :
    2 * y * (y ^ 4) ^ n < exp2 y := by
  have hy0 : 0 < y := by simpa only [Nat.cast_zero] using hy 0
  have hy2 : (2 : M) < y := by simpa only [Nat.cast_ofNat] using hy 2
  calc
    2 * y * (y ^ 4) ^ n = 2 * y ^ (4 * n + 1) := by rw [← pow_mul, pow_succ]; ring
    _ < y * y ^ (4 * n + 1) := mul_lt_mul_of_pos_right hy2 (pow_pos hy0 _)
    _ = y ^ (4 * n + 2) := by rw [show 4 * n + 2 = (4 * n + 1) + 1 by omega, pow_succ]; ring
    _ ≤ exp2 y := pow_le_exp2_of_nonstandard hI0 hy _

theorem avoided_positions_lt_square (hI0 : ModelsISigma 0 M ∅)
    {y I f w m : M} (hy : ∀ n : ℕ, (n : M) < y) (hI : 0 < I) (n : ℕ)
    (hdensity : I ≤ (y ^ 4) ^ n * f) (hhalf : f ≤ 2 * w)
    (hcount : powerM y m * w ≤ y * powerM (subM y 1) m * I) :
    m < y ^ 2 := by
  have hy1 : 1 ≤ y := by simpa only [Nat.cast_one] using (hy 1).le
  have hy2 : (2 : M) ≤ y := by simpa only [Nat.cast_ofNat] using (hy 2).le
  have hs : subM y 1 + 1 = y := subM_add_cancel hy1
  have hs1 : 1 ≤ subM y 1 := by
    apply (add_le_add_iff_right (1 : M)).mp
    rw [hs, show (1 : M) + 1 = 2 by norm_num]
    exact hy2
  have hsle : subM y 1 ≤ y := calc
    subM y 1 ≤ subM y 1 + 1 := le_self_add
    _ = y := hs
  by_contra hm
  have hmle : subM y 1 * y ≤ m := by
    calc
      subM y 1 * y ≤ y * y := mul_le_mul_of_nonneg_right hsle zero_le
      _ = y ^ 2 := by ring
      _ ≤ m := le_of_not_gt hm
  have hdecay : exp2 y * powerM (subM y 1) m ≤ powerM y m := by
    simpa only [hs] using powerM_geometric_decay hI0 hs1 hmle
  have hQpos : 0 < powerM (subM y 1) m :=
    powerM_pos hI0 (lt_of_lt_of_le one_pos hs1) m
  have hupper : exp2 y * (powerM (subM y 1) m * I) ≤
      (2 * y * (y ^ 4) ^ n) * (powerM (subM y 1) m * I) := by
    calc
      exp2 y * (powerM (subM y 1) m * I) = (exp2 y * powerM (subM y 1) m) * I := by ring
      _ ≤ powerM y m * I := mul_le_mul_of_nonneg_right hdecay zero_le
      _ ≤ powerM y m * ((y ^ 4) ^ n * f) := mul_le_mul_of_nonneg_left hdensity zero_le
      _ ≤ powerM y m * ((y ^ 4) ^ n * (2 * w)) := by gcongr
      _ = (2 * (y ^ 4) ^ n) * (powerM y m * w) := by ring
      _ ≤ (2 * (y ^ 4) ^ n) * (y * powerM (subM y 1) m * I) :=
        mul_le_mul_of_nonneg_left hcount zero_le
      _ = (2 * y * (y ^ 4) ^ n) * (powerM (subM y 1) m * I) := by ring
  exact not_lt_of_ge hupper
    (mul_lt_mul_of_pos_right (table_polynomial_lt_exp2 hI0 hy n) (mul_pos hQpos hI))

theorem pruning_labels_lt_table_positions {y : M}
    (hy : ∀ n : ℕ, (n : M) < y) (d : ℕ) :
    2 ^ (d + 1) * y ^ 2 < y ^ 4 := by
  have hy0 : 0 < y := by simpa only [Nat.cast_zero] using hy 0
  have hy1 : 1 ≤ y := by simpa only [Nat.cast_one] using (hy 1).le
  have hc : (2 : M) ^ (d + 1) < y := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hy (2 ^ (d + 1))
  calc
    2 ^ (d + 1) * y ^ 2 < y * y ^ 2 := mul_lt_mul_of_pos_right hc (pow_pos hy0 _)
    _ ≤ (y * y) * y ^ 2 := mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 (zero_le : (0 : M) ≤ y)) zero_le
    _ = y ^ 4 := by ring

end Pigeonhole_Principle.RandomBlock
