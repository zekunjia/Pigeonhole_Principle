module

public import Pigeonhole_Principle.InternalPowerCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem powerM_add (hI0 : ModelsISigma 0 M ∅) (b m n : M) :
    powerM b (m + n) = powerM b m * powerM b n := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      powerM b (m + v 0) = powerM b m * powerM b (v 0)) :=
    ((Delta0Function.const b).powerM hI0 ((Delta0Function.const m).add (.var 0))).eq
      ((Delta0Function.const (powerM b m)).mul ((Delta0Function.const b).powerM hI0 (.var 0)))
  apply hp.induction hI0
  · change powerM b (m + 0) = powerM b m * powerM b 0
    rw [add_zero, powerM_zero hI0, mul_one]
  · intro i ih
    change powerM b (m + i) = powerM b m * powerM b i at ih
    change powerM b (m + (i + 1)) = powerM b m * powerM b (i + 1)
    rw [← add_assoc, powerM_succ hI0, powerM_succ hI0, ih]
    ring

theorem powerM_pos (hI0 : ModelsISigma 0 M ∅) {b : M} (hb : 0 < b) (n : M) :
    0 < powerM b n := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦ 0 < powerM b (v 0)) :=
    (Delta0Function.const 0).lt ((Delta0Function.const b).powerM hI0 (.var 0))
  apply hp.induction hI0
  · change 0 < powerM b 0
    rw [powerM_zero hI0]
    exact one_pos
  · intro i ih
    change 0 < powerM b (i + 1)
    rw [powerM_succ hI0]
    exact mul_pos hb ih

theorem one_le_powerM (hI0 : ModelsISigma 0 M ∅) {b : M} (hb : 1 ≤ b) (n : M) :
    1 ≤ powerM b n := by
  simpa only [zero_add] using
    (add_one_le_iff.mpr (powerM_pos hI0 (lt_of_lt_of_le one_pos hb) n))

theorem powerM_one (hI0 : ModelsISigma 0 M ∅) (n : M) : powerM (1 : M) n = 1 := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦ powerM 1 (v 0) = 1) :=
    ((Delta0Function.const 1).powerM hI0 (.var 0)).eq (.const 1)
  apply hp.induction hI0 (powerM_zero hI0 1)
  intro i ih
  change powerM 1 (i + 1) = 1
  rw [powerM_succ hI0, one_mul]
  exact ih

theorem powerM_mono_base (hI0 : ModelsISigma 0 M ∅) {b c : M} (hbc : b ≤ c) (n : M) :
    powerM b n ≤ powerM c n := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦ powerM b (v 0) ≤ powerM c (v 0)) :=
    ((Delta0Function.const b).powerM hI0 (.var 0)).le
      ((Delta0Function.const c).powerM hI0 (.var 0))
  apply hp.induction hI0
  · change powerM b 0 ≤ powerM c 0
    rw [powerM_zero hI0, powerM_zero hI0]
  · intro i ih
    change powerM b (i + 1) ≤ powerM c (i + 1)
    rw [powerM_succ hI0, powerM_succ hI0]
    exact mul_le_mul hbc ih zero_le zero_le

theorem powerM_mono_exponent (hI0 : ModelsISigma 0 M ∅) {b m n : M}
    (hb : 1 ≤ b) (hmn : m ≤ n) : powerM b m ≤ powerM b n := by
  obtain ⟨d, hd⟩ := exists_add_of_le hmn
  rw [hd, powerM_add hI0]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_powerM hI0 hb d)
    (zero_le : (0 : M) ≤ powerM b m)

theorem powerM_mul_base (hI0 : ModelsISigma 0 M ∅) (b c n : M) :
    powerM (b * c) n = powerM b n * powerM c n := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      powerM (b * c) (v 0) = powerM b (v 0) * powerM c (v 0)) :=
    ((Delta0Function.const (b * c)).powerM hI0 (.var 0)).eq
      (((Delta0Function.const b).powerM hI0 (.var 0)).mul
        ((Delta0Function.const c).powerM hI0 (.var 0)))
  apply hp.induction hI0
  · change powerM (b * c) 0 = powerM b 0 * powerM c 0
    rw [powerM_zero hI0, powerM_zero hI0, powerM_zero hI0, one_mul]
  · intro i ih
    change powerM (b * c) i = powerM b i * powerM c i at ih
    change powerM (b * c) (i + 1) = powerM b (i + 1) * powerM c (i + 1)
    rw [powerM_succ hI0, powerM_succ hI0, powerM_succ hI0, ih]
    ring

theorem powerM_mul_exponent (hI0 : ModelsISigma 0 M ∅) (b m n : M) :
    powerM b (m * n) = powerM (powerM b m) n := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      powerM b (m * v 0) = powerM (powerM b m) (v 0)) :=
    ((Delta0Function.const b).powerM hI0 ((Delta0Function.const m).mul (.var 0))).eq
      ((Delta0Function.const (powerM b m)).powerM hI0 (.var 0))
  apply hp.induction hI0
  · change powerM b (m * 0) = powerM (powerM b m) 0
    rw [mul_zero, powerM_zero hI0, powerM_zero hI0]
  · intro i ih
    change powerM b (m * i) = powerM (powerM b m) i at ih
    change powerM b (m * (i + 1)) = powerM (powerM b m) (i + 1)
    rw [mul_add, mul_one, powerM_add hI0, powerM_succ hI0, ih, mul_comm]

theorem powerM_exp2_base (hI0 : ModelsISigma 0 M ∅) (b n : M) :
    powerM (exp2 b) n = exp2 (b * n) := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      powerM (exp2 b) (v 0) = exp2 (b * v 0)) :=
    ((Delta0Function.const (exp2 b)).powerM hI0 (.var 0)).eq
      (((Delta0Function.const b).mul (.var 0)).exp2)
  apply hp.induction hI0
  · change powerM (exp2 b) 0 = exp2 (b * 0)
    rw [powerM_zero hI0, mul_zero, exp2_zero]
  · intro i ih
    change powerM (exp2 b) i = exp2 (b * i) at ih
    change powerM (exp2 b) (i + 1) = exp2 (b * (i + 1))
    rw [powerM_succ hI0, ih, ← exp2_add]
    congr 1
    ring

theorem powerM_two (hI0 : ModelsISigma 0 M ∅) (n : M) : powerM (2 : M) n = exp2 n := by
  simpa only [exp2_one, one_mul] using powerM_exp2_base hI0 1 n

theorem powerM_natCast (hI0 : ModelsISigma 0 M ∅) (b : M) (n : ℕ) :
    powerM b (n : M) = b ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, powerM_zero hI0, pow_zero]
  | succ n ih => rw [Nat.cast_add_one, powerM_succ hI0, ih, pow_succ, mul_comm]

end Pigeonhole_Principle
