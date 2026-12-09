module

public import Pigeonhole_Principle.ThinningProductPermutation

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

theorem nonstandard_sub_nat {η : M} (hη : ∀ m : ℕ, (m : M) < η) (a : ℕ) :
    ∀ m : ℕ, (m : M) < subM η (a : M) := by
  intro m
  have ha : (a : M) ≤ η := (hη a).le
  have hm : (m : M) + (a : M) < η := by simpa only [Nat.cast_add] using hη (m + a)
  rw [← subM_add_cancel ha] at hm
  exact (add_lt_add_iff_right (a : M)).mp hm

theorem subM_subM_nat {η : M} (hη : ∀ m : ℕ, (m : M) < η) (a b : ℕ) :
    subM (subM η (a : M)) (b : M) = subM η ((a + b : ℕ) : M) := by
  have ha : (a : M) ≤ η := (hη a).le
  have hb : (b : M) ≤ subM η (a : M) := (nonstandard_sub_nat hη a b).le
  have hab : ((a + b : ℕ) : M) ≤ η := (hη (a + b)).le
  symm
  apply (subM_eq_iff hab).mpr
  rw [Nat.cast_add, add_assoc, add_subM_cancel hb, add_subM_cancel ha]

theorem tower_shift_nat (hI1 : ModelsFirstOrderISigma 1 M) {η : M}
    (hη : ∀ m : ℕ, (m : M) < η) (a : ℕ) (x : M) :
    towerM hI1 (a : M) (towerM hI1 (subM η (a : M)) x) = towerM hI1 η x := by
  rw [← towerM_add, add_subM_cancel (hη a).le]

theorem thinning_height_succ {η : M} (hη : ∀ m : ℕ, (m : M) < η) (h : ℕ) :
    subM (subM η 12) ((12 * h : ℕ) : M) = subM η ((12 * (h + 1) : ℕ) : M) := by
  have he := subM_subM_nat hη 12 (12 * h)
  simpa only [Nat.cast_ofNat, show 12 + 12 * h = 12 * (h + 1) by omega] using he

theorem thinning_bound_ge_three (h k : ℕ) (hk : 1 ≤ k) :
    (3 : M) ≤ ((3 * 6 ^ h * k : ℕ) : M) := by
  have hn : 3 ≤ 3 * 6 ^ h * k := by
    have hp : 1 ≤ 6 ^ h := Nat.one_le_pow h 6 (by omega)
    calc 3 = 3 * 1 * 1 := by norm_num
         _ ≤ 3 * 6 ^ h * k := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp) hk
  simpa only [Nat.cast_ofNat] using ExpArith.natCast_strictMono.monotone hn

end Pigeonhole_Principle.Thinning
