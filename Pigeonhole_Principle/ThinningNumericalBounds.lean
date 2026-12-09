module

public import Pigeonhole_Principle.RamseyTowerBounds

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exp2_le_tower_of_height_pos (hI1 : ModelsFirstOrderISigma 1 M)
    {g : M} (hg : 1 ≤ g) (x : M) : exp2 x ≤ towerM hI1 g x := by
  have hx : x ≤ 4 * x := by
    calc x = 1 * x := (one_mul _).symm
         _ ≤ 4 * x := by gcongr; norm_num
  calc
    exp2 x ≤ twStep x := exp2_mono hx
    _ = towerM hI1 1 x := by
      rw [show (1 : M) = 0 + 1 by simp, towerM_succ, towerM_zero]
    _ ≤ towerM hI1 g x := towerM_mono_height hI1 hg x

theorem thinning_label_square_le_exp2 (hI0 : ModelsISigma 0 M ∅)
    {t labels : M} (ht : ∀ m : ℕ, (m : M) < t) (h k : ℕ)
    (hlabels : labels ≤ (k : M) * t ^ (2 * h)) :
    324 * labels ^ 2 ≤ exp2 t := by
  calc
    324 * labels ^ 2 ≤ 324 * ((k : M) * t ^ (2 * h)) ^ 2 := by gcongr
    _ = ((324 * k ^ 2 : ℕ) : M) * t ^ (4 * h) := by
      rw [mul_pow, ← pow_mul, show 2 * h * 2 = 4 * h by omega]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ exp2 t := nat_mul_pow_le_exp2_of_nonstandard hI0 ht (324 * k ^ 2) (4 * h)

theorem thinning_label_square_le_tower_four (hI1 : ModelsFirstOrderISigma 1 M)
    {t labels : M} (ht : ∀ m : ℕ, (m : M) < t) (h k : ℕ)
    (hlabels : labels ≤ (k : M) * t ^ (2 * h)) :
    324 * labels ^ 2 ≤ towerM hI1 4 t :=
  (thinning_label_square_le_exp2 ((modelsFirstOrderISigma_iff 0 M).mp hI1.zero)
    ht h k hlabels).trans (exp2_le_tower_of_height_pos hI1 (by norm_num) t)

theorem thinning_spacing_size (hI1 : ModelsFirstOrderISigma 1 M)
    {t : M} (ht : ∀ m : ℕ, (m : M) < t) : 5 * t + 10 ≤ towerM hI1 4 t := by
  have ht1 : 1 ≤ t := by simpa only [Nat.cast_one] using (ht 1).le
  have hten : (10 : M) ≤ 10 * t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (show (0 : M) ≤ 10 from zero_le)
  calc
    5 * t + 10 ≤ 5 * t + 10 * t := add_le_add le_rfl hten
    _ = 15 * t ^ 1 := by ring
    _ ≤ exp2 t := by simpa only [Nat.cast_ofNat] using
      nat_mul_pow_le_exp2_of_nonstandard ((modelsFirstOrderISigma_iff 0 M).mp hI1.zero) ht 15 1
    _ ≤ towerM hI1 4 t := exp2_le_tower_of_height_pos hI1 (by norm_num) t

theorem thinning_color_count_bound (hI1 : ModelsFirstOrderISigma 1 M)
    {t labels : M} (ht : ∀ m : ℕ, (m : M) < t) (h k : ℕ)
    (hlabels : labels ≤ (k : M) * t ^ (2 * h)) :
    exp2 (324 * labels ^ 2) ≤ exp2 ((towerM hI1 4 t) ^ 3) := by
  apply exp2_mono
  apply (thinning_label_square_le_tower_four hI1 ht h k hlabels).trans
  have h1 : 1 ≤ towerM hI1 4 t := by
    exact (show (1 : M) ≤ t from (by simpa only [Nat.cast_one] using (ht 1).le)).trans
      (le_towerM hI1 4 t)
  simpa only [pow_one] using pow_le_pow_right' h1 (show (1 : ℕ) ≤ 3 by omega)

theorem pairIndexBound_le_five_square (x : M) : pairIndexBound x ≤ 5 * (x + 1) ^ 2 := by
  have h1 : 1 ≤ x + 1 := le_add_self
  have hx2 : x + 1 ≤ (x + 1) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right' h1 (show (1 : ℕ) ≤ 2 by omega)
  have ha : x + x ≤ 2 * (x + 1) := by
    calc x + x ≤ (x + 1) + (x + 1) := add_le_add le_self_add le_self_add
         _ = 2 * (x + 1) := (two_mul _).symm
  have hb : x + x + 1 ≤ 2 * (x + 1) := by
    calc x + x + 1 = x + (x + 1) := by ring
         _ ≤ (x + 1) + (x + 1) := add_le_add le_self_add le_rfl
         _ = 2 * (x + 1) := (two_mul _).symm
  calc
    pairIndexBound x = (x + x) * (x + x + 1) + (x + 1) := by
      unfold pairIndexBound
      ring
    _ ≤ (2 * (x + 1)) * (2 * (x + 1)) + (x + 1) ^ 2 := by gcongr
    _ = 5 * (x + 1) ^ 2 := by ring

theorem thinning_nat_mul_pairIndexBound_le_exp2 (hI0 : ModelsISigma 0 M ∅)
    {t labels : M} (ht : ∀ m : ℕ, (m : M) < t) (c h k : ℕ)
    (hlabels : labels ≤ (k : M) * t ^ (2 * h)) :
    (c : M) * pairIndexBound labels ≤ exp2 t := by
  have ht1 : 1 ≤ t := by simpa only [Nat.cast_one] using (ht 1).le
  have hp : 1 ≤ t ^ (2 * h) := one_le_pow_of_one_le' ht1 _
  have hls : labels + 1 ≤ ((k + 1 : ℕ) : M) * t ^ (2 * h) := by
    calc
      labels + 1 ≤ (k : M) * t ^ (2 * h) + t ^ (2 * h) := add_le_add hlabels hp
      _ = ((k + 1 : ℕ) : M) * t ^ (2 * h) := by rw [Nat.cast_add_one]; ring
  calc
    (c : M) * pairIndexBound labels ≤ (c : M) * (5 * (labels + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (pairIndexBound_le_five_square labels) zero_le
    _ ≤ (c : M) * (5 * (((k + 1 : ℕ) : M) * t ^ (2 * h)) ^ 2) := by gcongr
    _ = ((5 * c * (k + 1) ^ 2 : ℕ) : M) * t ^ (4 * h) := by
      rw [mul_pow, ← pow_mul, show 2 * h * 2 = 4 * h by omega]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ exp2 t := nat_mul_pow_le_exp2_of_nonstandard hI0 ht (5 * c * (k + 1) ^ 2) (4 * h)

end Pigeonhole_Principle
