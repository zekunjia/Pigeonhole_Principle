module

public import Pigeonhole_Principle.Arithmetic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exp2_two_succ (t : M) : exp2 (2 * (t + 1)) = 4 * exp2 (2 * t) := by
  rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
    exp2_succ_eq_two_mul, exp2_succ_eq_two_mul]
  ring

theorem two_mul_exp2_le_of_card_delete {t c d : M}
    (hcard : exp2 (2 * (t + 1)) ≤ c) (hdel : d + 1 = c) :
    2 * exp2 (2 * t) ≤ d := by
  have hlt : 2 * exp2 (2 * t) < 4 * exp2 (2 * t) := by
    calc
      2 * exp2 (2 * t) < 2 * exp2 (2 * t) + 2 * exp2 (2 * t) :=
        lt_add_of_pos_right _ (mul_pos ExpArith.two_pos (exp2_pos _))
      _ = 4 * exp2 (2 * t) := by ring
  have hle : 4 * exp2 (2 * t) ≤ d + 1 := by
    rwa [exp2_two_succ, ← hdel] at hcard
  exact lt_add_one_iff.mp (lt_of_lt_of_le hlt hle)

theorem lt_two_iff (i : M) : i < 2 ↔ i = 0 ∨ i = 1 := by
  constructor
  · intro hi
    by_cases hz : i = 0
    · exact Or.inl hz
    · right
      have hpos : 0 < i := lt_of_le_of_ne zero_le (Ne.symm hz)
      have hge : (1 : M) ≤ i := by
        simpa only [zero_add] using add_one_le_iff.mpr hpos
      have hle : i ≤ 1 := lt_add_one_iff.mp (by
        simpa only [one_add_one_eq_two] using hi)
      exact le_antisymm hle hge
  · rintro (rfl | rfl)
    · exact ExpArith.two_pos
    · rw [← one_add_one_eq_two]
      exact ExpArith.lt_add_one 1

end Pigeonhole_Principle
