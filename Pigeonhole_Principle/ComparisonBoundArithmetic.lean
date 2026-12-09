module

public import Pigeonhole_Principle.Arithmetic
public import Pigeonhole_Principle.InternalCardinality

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def ceilDivM (a b : M) : M := by
  classical
  exact if modM a b = 0 then divM a b else divM a b + 1

theorem le_mul_ceilDivM (hI0 : ModelsISigma 0 M ∅) {a b : M}
    (hb : 0 < b) : a ≤ b * ceilDivM a b := by
  classical
  have hd := mul_divM_add_modM hI0 (a := a) hb
  unfold ceilDivM
  split_ifs with hz
  · simpa only [hz, add_zero] using hd.ge
  · calc
      a = b * divM a b + modM a b := hd.symm
      _ ≤ b * divM a b + b := add_le_add le_rfl (modM_lt hI0 hb).le
      _ = b * (divM a b + 1) := by rw [mul_add, mul_one]

theorem ceilDivM_le_iff (hI0 : ModelsISigma 0 M ∅) {a b q : M}
    (hb : 0 < b) : ceilDivM a b ≤ q ↔ a ≤ b * q := by
  classical
  constructor
  · intro h
    exact le_trans (le_mul_ceilDivM hI0 hb) (mul_le_mul_of_nonneg_left h zero_le)
  · intro ha
    have hd := mul_divM_add_modM hI0 (a := a) hb
    unfold ceilDivM
    split_ifs with hz
    · have heq : b * divM a b = a := by simpa only [hz, add_zero] using hd
      exact (mul_le_mul_iff_right₀ hb).mp (calc
        b * divM a b = a := heq
        _ ≤ b * q := ha)
    · apply add_one_le_iff.mpr
      by_contra hn
      have hq : q ≤ divM a b := le_of_not_gt hn
      have hr : 0 < modM a b := lt_of_le_of_ne zero_le (Ne.symm hz)
      have hlt : b * divM a b < a := calc
        b * divM a b < b * divM a b + modM a b := lt_add_of_pos_right _ hr
        _ = a := hd
      exact (not_lt_of_ge (ha.trans (mul_le_mul_of_nonneg_left hq zero_le))) hlt

theorem ceilDivM_pos (hI0 : ModelsISigma 0 M ∅) {a b : M}
    (ha : 0 < a) (hb : 0 < b) : 0 < ceilDivM a b := by
  have h := le_mul_ceilDivM (a := a) hI0 hb
  by_contra hn
  have hz : ceilDivM a b = 0 := le_antisymm (le_of_not_gt hn) zero_le
  rw [hz, mul_zero] at h
  exact not_le_of_gt ha h

theorem ceilDivM_one (hI0 : ModelsISigma 0 M ∅) (a : M) : ceilDivM a 1 = a := by
  apply le_antisymm
  · exact (ceilDivM_le_iff hI0 zero_lt_one).mpr (by rw [one_mul])
  · simpa only [one_mul] using le_mul_ceilDivM (a := a) hI0 zero_lt_one

theorem comparison_mass_contradiction {b q c d r : M}
    (hbound : b ≤ c * q) (hcount : d ≤ b) (hpartition : d + r = b + q)
    (hsmall : (c + 1) * r < b + q) : False := by
  have hqr : q ≤ r := by
    apply (add_le_add_iff_left b).mp
    calc
      b + q = d + r := hpartition.symm
      _ ≤ b + r := add_le_add hcount le_rfl
  have hlarge : b + q ≤ (c + 1) * r := calc
    b + q ≤ c * q + q := add_le_add hbound le_rfl
    _ = (c + 1) * q := by rw [add_mul, one_mul]
    _ ≤ (c + 1) * r := mul_le_mul_of_nonneg_left hqr zero_le
  exact not_lt_of_ge hlarge hsmall

end Pigeonhole_Principle
