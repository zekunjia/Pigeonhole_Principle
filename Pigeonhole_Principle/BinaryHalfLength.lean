module

public import Pigeonhole_Principle.BinaryInterleavingRelations
public import Pigeonhole_Principle.WeightAveragingDivision

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem divM_mono_left (hI0 : ModelsISigma 0 M ∅) {a a' b : M}
    (hb : 0 < b) (haa : a ≤ a') : divM a b ≤ divM a' b := by
  by_contra hn
  have hq : divM a' b + 1 ≤ divM a b := add_one_le_iff.mpr (lt_of_not_ge hn)
  have hlo : b * divM a b ≤ a :=
    le_trans le_self_add (mul_divM_add_modM hI0 (a := a) hb).le
  have hhi : a' < b * (divM a' b + 1) := by
    calc a' = b * divM a' b + modM a' b := (mul_divM_add_modM hI0 hb).symm
      _ < b * divM a' b + b := add_lt_add_right (modM_lt hI0 hb) _
      _ = b * (divM a' b + 1) := by ring
  exact not_lt_of_ge
    ((mul_le_mul_of_nonneg_left hq zero_le).trans (hlo.trans haa)) hhi

noncomputable def halfLength (σ : M) : M := divM (length σ) 2

theorem double_halfLength_le (hI0 : ModelsISigma 0 M ∅) (σ : M) :
    2 * halfLength σ ≤ length σ :=
  le_trans le_self_add (mul_divM_add_modM hI0 ExpArith.two_pos).le

theorem halfLength_le_code (hI0 : ModelsISigma 0 M ∅) (σ : M) :
    halfLength σ ≤ σ :=
  (divM_le hI0 ExpArith.two_pos).trans (mUnpair1_le hI0 σ)

theorem halfLength_mono (hI0 : ModelsISigma 0 M ∅) {σ τ : M}
    (h : Prefix σ τ) : halfLength σ ≤ halfLength τ :=
  divM_mono_left hI0 ExpArith.two_pos h.2.2.1

theorem halfLength_of_length_double (_hI0 : ModelsISigma 0 M ∅) {σ r : M}
    (hlen : length σ = 2 * r) : halfLength σ = r := by
  rw [halfLength, hlen]
  exact (divM_eq_and_modM_eq (q := r) (r := 0) (by simp) ExpArith.two_pos).1

theorem odd_position_lt_length (hI0 : ModelsISigma 0 M ∅) {σ x : M}
    (hx : x < halfLength σ) : 2 * x + 1 < length σ :=
  (odd_lt_double hx).trans_le (double_halfLength_le hI0 σ)

theorem column_halfLength_prefix (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {σ τ : M} (h : Prefix σ τ) :
    Prefix (column b σ (halfLength σ)) (column b τ (halfLength τ)) :=
  column_prefix hI0 hb h (halfLength_mono hI0 h) (double_halfLength_le hI0 σ)

theorem halfLength_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 1 → M ↦ halfLength (v 0)) :=
  Delta0Function.quotient hI0 (.unpairLeft hI0 (.var 0)) (.const 2)

end Pigeonhole_Principle.BinaryString
