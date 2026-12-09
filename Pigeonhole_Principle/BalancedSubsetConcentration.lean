module

public import Pigeonhole_Principle.BalancedSubsetAveraging
public import Pigeonhole_Principle.HalfConcentration

@[expose] public section

namespace Pigeonhole_Principle.BalancedSubset

open ExpArith

variable {M : Type*} [ExpArith M] {n : ℕ}

theorem Family.halfConcentrated_of_hits (hI : ModelsFirstOrderISigma n M) {h : M}
    (F : Family h) (hh : 0 < h) (S : WitnessSystem n M)
    (hdom : ∀ e, S.Mem e → e < F.size)
    (hhit : ∀ x < 2 * h, ∃ z, ∀ e < F.size,
      bitM (F.entry e) x = 1 → S.Rel e z) : S.HalfConcentrated := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  intro μ hpos
  have howner : ∀ p < μ.copyBound, bitM μ.copies p = 1 → mUnpair1 p < F.size :=
    fun p hp hcopy ↦ hdom _ (μ.mem_owner hp hcopy)
  obtain ⟨x, hx, E, _hE, hEs, hEc⟩ := F.exists_weak_avoid hI0 hh
    μ.copyBound μ.copies mUnpair1 (Delta0Function.unpair1 hI0) howner
  have hownerE : ∀ p < μ.copyBound, bitM E p = 1 → mUnpair1 p < F.size :=
    fun p hp hbit ↦ howner p hp ((hEs p hp).mp hbit).1
  obtain ⟨y, hy, D, _hD, hDs, hDc⟩ := F.exists_weak_avoid hI0 hh
    μ.copyBound E mUnpair1 (Delta0Function.unpair1 hI0) hownerE
  obtain ⟨z, hz⟩ := hhit x hx
  obtain ⟨w, hw⟩ := hhit y hy
  let W := z + w + 1
  have hzW : z < W := lt_of_le_of_lt le_self_add (ExpArith.lt_add_one (z + w))
  have hwW : w < W := lt_of_le_of_lt le_add_self (ExpArith.lt_add_one (z + w))
  obtain ⟨H, hH⟩ := S.remaining_exists hI W
  obtain ⟨R, hR⟩ := S.weightedRemaining_of_remaining hI0 μ hH
  have hsub : cardMask μ.copyBound R ≤ cardMask μ.copyBound D := by
    apply cardMask_le_of_bits_le hI0 μ.copyBound
    intro p hp
    rcases bitM_eq_zero_or_one hI0 R p with hzero | hone
    · rw [hzero]
      exact zero_le
    · have hremain := (hR.2 p hp).mp hone
      have he := howner p hp hremain.1
      have havoidX : bitM (F.entry (mUnpair1 p)) x ≠ 1 :=
        fun hbit ↦ hremain.2 ⟨z, hzW, hz _ he hbit⟩
      have havoidY : bitM (F.entry (mUnpair1 p)) y ≠ 1 :=
        fun hbit ↦ hremain.2 ⟨w, hwW, hw _ he hbit⟩
      have hDp := (hDs p hp).mpr ⟨(hEs p hp).mpr ⟨hremain.1, havoidX⟩, havoidY⟩
      rw [hone, hDp]
  have hfour : 2 * (2 * cardMask μ.copyBound D) ≤ μ.norm :=
    le_trans (mul_le_mul_of_nonneg_left hDc zero_le) hEc
  have hsmall : 2 * cardMask μ.copyBound D < μ.norm := by
    by_cases hzero : cardMask μ.copyBound D = 0
    · simpa only [hzero, mul_zero] using hpos
    · have hdpos : 0 < cardMask μ.copyBound D := lt_of_le_of_ne zero_le (Ne.symm hzero)
      have hp : 0 < 2 * cardMask μ.copyBound D := mul_pos ExpArith.two_pos hdpos
      have hs : 2 * cardMask μ.copyBound D < 2 * (2 * cardMask μ.copyBound D) := by
        simpa only [two_mul] using lt_add_of_pos_right (2 * cardMask μ.copyBound D) hp
      exact lt_of_lt_of_le hs hfour
  exact ⟨W, R, hR, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsub zero_le) hsmall⟩

end Pigeonhole_Principle.BalancedSubset
