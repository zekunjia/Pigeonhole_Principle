module

public import Pigeonhole_Principle.CodedSetOperations
public import Pigeonhole_Principle.PairColor

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem mPair_mono_left (hI0 : ModelsISigma 0 M S) {z z' x : M}
    (h : z ≤ z') : mPair z x ≤ mPair z' x := by
  have hsum : z + x ≤ z' + x := add_le_add_left h x
  have hdouble : 2 * mPair z x ≤ 2 * mPair z' x := by
    rw [← (mPair_eq_iff hI0).mp rfl, ← (mPair_eq_iff hI0).mp rfl]
    exact add_le_add_left
      (mul_le_mul hsum (add_le_add_left hsum 1) zero_le zero_le) _
  by_contra hnot
  exact not_lt_of_ge hdouble (mul_lt_mul_of_pos_left (not_le.mp hnot) ExpArith.two_pos)

theorem mPair_mono_right (hI0 : ModelsISigma 0 M S) {x y y' : M}
    (h : y ≤ y') : mPair x y ≤ mPair x y' := by
  have hsum : x + y ≤ x + y' := add_le_add_right h x
  have hdouble : 2 * mPair x y ≤ 2 * mPair x y' := by
    rw [← (mPair_eq_iff hI0).mp rfl, ← (mPair_eq_iff hI0).mp rfl]
    exact add_le_add
      (mul_le_mul hsum (add_le_add_left hsum 1) zero_le zero_le)
      (mul_le_mul_of_nonneg_left h zero_le)
  by_contra hnot
  exact not_lt_of_ge hdouble (mul_lt_mul_of_pos_left (not_le.mp hnot) ExpArith.two_pos)

theorem mPair_strictMono_left (hI0 : ModelsISigma 0 M S) (x : M) :
    StrictMono (fun z ↦ mPair z x) := by
  intro z z' h
  exact lt_of_le_of_ne (mPair_mono_left hI0 h.le)
    (fun heq ↦ (ne_of_lt h) ((mPair_injective hI0 heq).1))

theorem mPair_strictMono_right (hI0 : ModelsISigma 0 M S) (x : M) :
    StrictMono (fun y ↦ mPair x y) := by
  intro y y' h
  exact lt_of_le_of_ne (mPair_mono_right hI0 h.le)
    (fun heq ↦ (ne_of_lt h) ((mPair_injective hI0 heq).2))

theorem cardMask_lt_of_proper_subset (hI0 : ModelsISigma 0 M S)
    (B H A : M) (hH : H < exp2 B) (hsub : MaskSubset B H A)
    (x : M) (hx : x < B) (hAx : bitM A x = 1) (hHx : bitM H x = 0) :
    cardMask B H < cardMask B A := by
  obtain ⟨_, hcard, hbits⟩ := insert_bit hI0 B H x hH hx hHx
  have hle : cardMask B (H + exp2 x) ≤ cardMask B A := by
    apply cardMask_le_of_bits_le hI0 B
    intro t ht
    rcases bitM_eq_zero_or_one hI0 (H + exp2 x) t with hz | ho
    · rw [hz]
      exact zero_le
    · have hAt : bitM A t = 1 := by
        rcases (hbits t).mp ho with htx | hHt
        · simpa only [htx] using hAx
        · exact hsub t ht hHt
      rw [ho, hAt]
  rw [hcard] at hle
  exact lt_of_lt_of_le (ExpArith.lt_add_one _) hle

end Pigeonhole_Principle
