module

public import Pigeonhole_Principle.InternalPowerLaws

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem powerM_bernoulli (hI0 : ModelsISigma 0 M ∅) (t n : M) :
    powerM t (n + 1) + (n + 1) * powerM t n ≤ powerM (t + 1) (n + 1) := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      powerM t (v 0 + 1) + (v 0 + 1) * powerM t (v 0) ≤
        powerM (t + 1) (v 0 + 1)) :=
    (((Delta0Function.const t).powerM hI0 ((Delta0Function.var 0).add (.const 1))).add
      (((Delta0Function.var 0).add (.const 1)).mul
        ((Delta0Function.const t).powerM hI0 (.var 0)))).le
      ((Delta0Function.const (t + 1)).powerM hI0 ((Delta0Function.var 0).add (.const 1)))
  apply hp.induction hI0
  · change powerM t (0 + 1) + (0 + 1) * powerM t 0 ≤ powerM (t + 1) (0 + 1)
    rw [powerM_succ hI0, powerM_succ hI0, powerM_zero hI0, powerM_zero hI0]
    simp only [zero_add, mul_one, le_refl]
  · intro m ih
    change powerM t (m + 1) + (m + 1) * powerM t m ≤ powerM (t + 1) (m + 1) at ih
    change powerM t (m + 1 + 1) + (m + 1 + 1) * powerM t (m + 1) ≤
      powerM (t + 1) (m + 1 + 1)
    calc
      powerM t (m + 1 + 1) + (m + 1 + 1) * powerM t (m + 1) ≤
          (powerM t (m + 1 + 1) + (m + 1 + 1) * powerM t (m + 1)) +
            (m + 1) * powerM t m := le_self_add
      _ = (t + 1) * (powerM t (m + 1) + (m + 1) * powerM t m) := by
        rw [powerM_succ hI0 t (m + 1), powerM_succ hI0 t m]
        ring
      _ ≤ (t + 1) * powerM (t + 1) (m + 1) :=
        mul_le_mul_of_nonneg_left ih zero_le
      _ = powerM (t + 1) (m + 1 + 1) := (powerM_succ hI0 _ _).symm

theorem powerM_block_double (hI0 : ModelsISigma 0 M ∅) {t : M} (ht : 1 ≤ t) :
    2 * powerM t t ≤ powerM (t + 1) t := by
  have hs : subM t 1 + 1 = t := subM_add_cancel ht
  have hb := powerM_bernoulli hI0 t (subM t 1)
  rw [hs] at hb
  have hp : t * powerM t (subM t 1) = powerM t t := by
    rw [← powerM_succ hI0, hs]
  simpa only [hp, two_mul] using hb

theorem powerM_geometric_decay (hI0 : ModelsISigma 0 M ∅)
    {t H m : M} (ht : 1 ≤ t) (hblocks : t * H ≤ m) :
    exp2 H * powerM t m ≤ powerM (t + 1) m := by
  have hblock := powerM_mono_base hI0 (powerM_block_double hI0 ht) H
  rw [powerM_mul_base hI0, powerM_two hI0,
    ← powerM_mul_exponent hI0, ← powerM_mul_exponent hI0] at hblock
  obtain ⟨r, hm⟩ := exists_add_of_le hblocks
  calc
    exp2 H * powerM t m =
        (exp2 H * powerM t (t * H)) * powerM t r := by
      rw [hm, powerM_add hI0]
      ring
    _ ≤ powerM (t + 1) (t * H) * powerM (t + 1) r :=
      mul_le_mul hblock (powerM_mono_base hI0 (show t ≤ t + 1 from le_self_add) r)
        zero_le zero_le
    _ = powerM (t + 1) m := by rw [hm, powerM_add hI0]

end Pigeonhole_Principle
