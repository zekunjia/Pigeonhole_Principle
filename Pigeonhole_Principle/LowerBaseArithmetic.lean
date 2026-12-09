module

public import Pigeonhole_Principle.Arithmetic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def lowerBaseLength (d : M) : M := subM (exp2 (d + 1)) 1

theorem one_le_exp2M (d : M) : 1 ≤ exp2 d := by
  simpa only [zero_add] using add_one_le_iff.mpr (exp2_pos d)

theorem lowerBaseLength_eq (d : M) :
    lowerBaseLength d = 2 * subM (exp2 d) 1 + 1 := by
  apply (subM_eq_iff (one_le_exp2M (d + 1))).mpr
  calc
    1 + (2 * subM (exp2 d) 1 + 1) = 2 * (subM (exp2 d) 1 + 1) := by ring
    _ = 2 * exp2 d := by rw [subM_add_cancel (one_le_exp2M d)]
    _ = exp2 (d + 1) := (exp2_succ_eq_two_mul d).symm

theorem one_le_subM_exp2 {d : M} (hd : 0 < d) : 1 ≤ subM (exp2 d) 1 := by
  apply (add_le_add_iff_right (1 : M)).mp
  rw [subM_add_cancel (one_le_exp2M d), one_add_one_eq_two]
  have hd1 : (1 : M) ≤ d := by simpa only [zero_add] using add_one_le_iff.mpr hd
  simpa only [exp2_one] using exp2_mono hd1

theorem le_subM_exp2 (d : M) : d ≤ subM (exp2 d) 1 := by
  apply (add_le_add_iff_right (1 : M)).mp
  rw [subM_add_cancel (one_le_exp2M d)]
  exact add_one_le_iff.mpr (lt_exp2 d)

theorem le_lowerBaseLength (d : M) : d ≤ lowerBaseLength d := by
  rw [lowerBaseLength_eq, two_mul]
  exact (le_subM_exp2 d).trans
    ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))

theorem lowerBaseLength_nonstandard {d : M} (hd : ∀ k : ℕ, (k : M) < d) :
    ∀ k : ℕ, (k : M) < lowerBaseLength d :=
  fun k ↦ (hd k).trans_le (le_lowerBaseLength d)

end Pigeonhole_Principle
