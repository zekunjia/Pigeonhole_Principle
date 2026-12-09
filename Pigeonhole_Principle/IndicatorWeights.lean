module

public import Pigeonhole_Principle.UnitWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace CodedWeight

theorem copies_iff_indicator (hI0 : ModelsISigma 0 M ∅)
    {B A H : M} (μ : CodedWeight B A)
    (hsub : MaskSubset B H A)
    (hvalue : ∀ x < B, μ.value x = bitM H x) (p : M) (hp : p < μ.copyBound) :
    bitM μ.copies p = 1 ↔ ∃ x < B, bitM H x = 1 ∧ mPair x 0 = p := by
  rw [μ.copies_spec p hp]
  constructor
  · rintro ⟨hx, _hmem, hj⟩
    change mUnpair2 p < μ.value (mUnpair1 p) at hj
    rw [hvalue _ hx] at hj
    have hbit : bitM H (mUnpair1 p) = 1 := by
      rcases bitM_eq_zero_or_one hI0 H (mUnpair1 p) with hz | ho
      · rw [hz] at hj
        exact (not_lt_of_ge zero_le hj).elim
      · exact ho
    rw [hbit] at hj
    have hj0 : mUnpair2 p = 0 :=
      le_antisymm (lt_add_one_iff.mp (by simpa only [zero_add] using hj)) zero_le
    refine ⟨mUnpair1 p, hx, hbit, ?_⟩
    rw [← hj0]
    exact mPair_mUnpair hI0 p
  · rintro ⟨x, hx, hbit, hxp⟩
    rw [← hxp, weightCopy_pair_iff hI0]
    refine ⟨hx, hsub x hx hbit, ?_⟩
    change 0 < μ.value x
    rw [hvalue x hx, hbit]
    exact zero_lt_one

theorem norm_eq_card_of_indicator (hI0 : ModelsISigma 0 M ∅)
    {B A H : M} (μ : CodedWeight B A)
    (hsub : MaskSubset B H A)
    (hvalue : ∀ x < B, μ.value x = bitM H x) :
    μ.norm = cardMask B H := by
  apply cardMask_mPair_image hI0 B H μ.copyBound μ.copies
  · intro x hx
    exact mPair_lt_weightCopyBound hI0 hx (exp2_pos μ.width)
  · exact μ.copies_iff_indicator hI0 hsub hvalue

theorem exists_indicator (hI0 : ModelsISigma 0 M ∅)
    (B A H : M) (hsub : MaskSubset B H A) :
    ∃ μ : CodedWeight B A,
      (∀ x < B, μ.value x = bitM H x) ∧ μ.norm = cardMask B H := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦ bitM H (v 0)) :=
    Delta0Function.bit hI0 (.const H) (.var 0)
  obtain ⟨c, hc, hs⟩ := hf.exists_seq_code hI0 1 B (fun x _ ↦ by
    rw [exp2_one]
    exact lt_of_le_of_lt (bitM_le_one hI0 H x) one_lt_two)
  let μ := ofRow hI0 B A 1 c hc
  have hvalue : ∀ x < B, μ.value x = bitM H x := hs
  exact ⟨μ, hvalue, μ.norm_eq_card_of_indicator hI0 hsub hvalue⟩

end CodedWeight

end Pigeonhole_Principle
