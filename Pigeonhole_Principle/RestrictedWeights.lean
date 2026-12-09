module

public import Pigeonhole_Principle.WeightedConcentration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

namespace CodedWeight

theorem exists_masked_row (hI0 : ModelsISigma 0 M ∅) {B A : M}
    (μ : CodedWeight B A) (E : M) :
    ∃ c < exp2 (μ.width * B), ∀ x < B,
      seqAt μ.width c x = μ.value x * bitM E (mPair x 0) := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦
      μ.value (v 0) * bitM E (mPair (v 0) 0)) :=
    (Delta0Function.seq hI0 (.const μ.width) (.const μ.row) (.var 0)).mul
      (Delta0Function.bit hI0 (.const E)
        (Delta0Function.pair hI0 (.var 0) (.const 0)))
  obtain ⟨c, hc, hs⟩ := hf.exists_seq_code hI0 μ.width B (fun x _hx ↦ by
    simp only [Matrix.cons_val_zero]
    have hle := mul_le_mul_of_nonneg_left (bitM_le_one hI0 E (mPair x 0))
      (zero_le : (0 : M) ≤ μ.value x)
    exact lt_of_le_of_lt (by simpa only [mul_one] using hle) (μ.value_lt hI0 x))
  exact ⟨c, hc, fun x hx ↦ by simpa only [Matrix.cons_val_zero] using hs x hx⟩

end CodedWeight

namespace WitnessSystem

theorem exists_remaining_weight (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight S.bound S.code)
    {W E : M} (hE : S.IsWeightedRemaining μ W E) :
    ∃ ν : CodedWeight S.bound S.code,
      ν.copyBound = μ.copyBound ∧ ν.copies = E ∧
        ν.norm = cardMask μ.copyBound E := by
  obtain ⟨c, hc, hs⟩ := μ.exists_masked_row hI0 E
  have hspec : ∀ p < weightCopyBound S.bound μ.width,
      bitM E p = 1 ↔ WeightCopy S.bound S.code μ.width c p := by
    intro p hp
    constructor
    · intro hpE
      obtain ⟨hpμ, hnone⟩ := (hE.2 p hp).mp hpE
      obtain ⟨hx, hmem, hj⟩ := (μ.copies_spec p hp).mp hpμ
      change mUnpair2 p < μ.value (mUnpair1 p) at hj
      have hzero := μ.pair_mem hI0 hx hmem (lt_of_le_of_lt zero_le hj)
      have hcentre : bitM E (mPair (mUnpair1 p) 0) = 1 :=
        (hE.2 _ hzero.1).mpr ⟨hzero.2, by
          simpa only [mUnpair1_mPair hI0] using hnone⟩
      refine ⟨hx, hmem, ?_⟩
      rw [hs _ hx, hcentre, mul_one]
      exact hj
    · rintro ⟨hx, hmem, hj⟩
      rw [hs _ hx] at hj
      rcases bitM_eq_zero_or_one hI0 E (mPair (mUnpair1 p) 0) with hzero | hone
      · rw [hzero, mul_zero] at hj
        exact (not_lt_of_ge zero_le hj).elim
      · rw [hone, mul_one] at hj
        have hpμ := (μ.copies_spec p hp).mpr ⟨hx, hmem, hj⟩
        have hcentre := μ.pair_mem hI0 hx hmem (lt_of_le_of_lt zero_le hj)
        have hnone := ((hE.2 _ hcentre.1).mp hone).2
        exact (hE.2 p hp).mpr ⟨hpμ, by
          simpa only [mUnpair1_mPair hI0] using hnone⟩
  let ν : CodedWeight S.bound S.code :=
    ⟨μ.width, c, hc, E, hE.1, hspec⟩
  exact ⟨ν, rfl, rfl, rfl⟩

theorem weightedRemaining_compose (S : WitnessSystem n M)
    {μ ν : CodedWeight S.bound S.code} {W E V F : M}
    (hE : S.IsWeightedRemaining μ W E)
    (hbound : ν.copyBound = μ.copyBound) (hcopies : ν.copies = E)
    (hF : S.IsWeightedRemaining ν V F) :
    S.IsWeightedRemaining μ (max W V) F := by
  refine ⟨by simpa only [hbound] using hF.1, fun p hp ↦ ?_⟩
  have hpν : p < ν.copyBound := hbound.symm ▸ hp
  rw [hF.2 p hpν, hcopies, hE.2 p hp]
  constructor
  · rintro ⟨⟨hbit, hW⟩, hV⟩
    refine ⟨hbit, ?_⟩
    rintro ⟨z, hz, hr⟩
    rcases lt_max_iff.mp hz with hzW | hzV
    · exact hW ⟨z, hzW, hr⟩
    · exact hV ⟨z, hzV, hr⟩
  · rintro ⟨hbit, hmax⟩
    exact ⟨⟨hbit, fun ⟨z, hz, hr⟩ ↦
      hmax ⟨z, lt_of_lt_of_le hz (le_max_left _ _), hr⟩⟩,
      fun ⟨z, hz, hr⟩ ↦ hmax ⟨z, lt_of_lt_of_le hz (le_max_right _ _), hr⟩⟩

end WitnessSystem

end Pigeonhole_Principle
