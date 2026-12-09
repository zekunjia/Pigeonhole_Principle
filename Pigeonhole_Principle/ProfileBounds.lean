module

public import Pigeonhole_Principle.Hypergraph

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem profile_step_bound (r : ℕ) (Q k t : M) :
    exp2 (profileExponent r Q k * (t + 1)) =
      2 * (profileBound r Q k * exp2 (profileExponent r Q k * t)) := by
  rw [mul_add, mul_one, exp2_add]
  have h : exp2 (profileExponent r Q k) = 2 * profileBound r Q k := by
    exact exp2_succ_eq_two_mul _
  rw [h]
  ring

theorem profile_delete_size {r : ℕ} {Q k t c d : M}
    (hcard : exp2 (profileExponent r Q k * (t + 1)) ≤ c)
    (hdel : d + 1 = c) :
    profileBound r Q k * exp2 (profileExponent r Q k * t) ≤ d := by
  have hpos : 0 < profileBound r Q k * exp2 (profileExponent r Q k * t) :=
    mul_pos (exp2_pos _) (exp2_pos _)
  have hlt : profileBound r Q k * exp2 (profileExponent r Q k * t) <
      exp2 (profileExponent r Q k * (t + 1)) := by
    rw [profile_step_bound, two_mul]
    exact lt_add_of_pos_right _ hpos
  exact lt_add_one_iff.mp (lt_of_lt_of_le hlt (by simpa only [hdel] using hcard))

end Pigeonhole_Principle
