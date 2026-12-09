module

public import Pigeonhole_Principle.PairSetExtension
public import Pigeonhole_Principle.PairBoundArithmetic
public import Pigeonhole_Principle.FinitePartition
public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem pairRamseyPredicate_all (hI0 : ModelsISigma 0 M ∅)
    (B C a₀ a₁ : M) : ∀ t, PairRamseyPredicate B C a₀ a₁ t := by
  have hbase : PairRamseyPredicate B C a₀ a₁ 0 := by
    intro u _hu v _hv hsum A _hA _hsize
    have hu0 : u = 0 := le_antisymm
      (le_trans (le_add_of_nonneg_right zero_le) hsum) zero_le
    left
    simpa only [hu0] using HasHomogeneousMask.zero hI0 B C A 0
  have hstep : ∀ t, PairRamseyPredicate B C a₀ a₁ t →
      PairRamseyPredicate B C a₀ a₁ (t + 1) := by
    intro t ht u hu v hv hsum A hA hsize
    by_cases hsumold : u + v ≤ t
    · exact ht u hu v hv hsumold A hA hsize
    by_cases hu0 : u = 0
    · left
      simpa only [hu0] using HasHomogeneousMask.zero hI0 B C A 0
    by_cases hv0 : v = 0
    · right
      simpa only [hv0] using HasHomogeneousMask.zero hI0 B C A 1
    have hsumEq : u + v = t + 1 :=
      le_antisymm hsum (add_one_le_iff.mpr (lt_of_not_ge hsumold))
    have hpos : 0 < cardMask B A := lt_of_lt_of_le (exp2_pos _) hsize
    obtain ⟨p, hp, hpA, D, hD, hdel, hDbits⟩ :=
      exists_delete_least_bit hI0 B A hA hpos
    have hsizeD : 2 * exp2 (2 * t) ≤ cardMask B D :=
      two_mul_exp2_le_of_card_delete (by simpa only [hsumEq] using hsize) hdel
    obtain ⟨r, _hr, hrow⟩ := (pairColor_row_delta0Function hI0 C p).exists_seq_code
      hI0 1 B (by
        intro x _hx
        change pairColor C p x < exp2 1
        rw [exp2_one]
        exact lt_of_le_of_lt (pairColor_le_one hI0 C p x) one_lt_two)
    have hcolor : ∀ x < B, bitM D x = 1 → seqAt 1 r x < 2 := by
      intro x hx _hDx
      rw [hrow x hx]
      exact lt_of_le_of_lt (pairColor_le_one hI0 C p x) one_lt_two
    obtain ⟨i, hi, F, hF, hcardF, hfiber⟩ :=
      exists_monochromatic_subset_of_mul_le hI0 B D 1 r 2 (exp2 (2 * t))
        ExpArith.two_pos hsizeD hcolor
    have hsub : MaskSubset B F A := by
      intro x hx hFx
      exact ((hDbits x hx).mp (hfiber x hx hFx).1).1
    have hgreater : ∀ x < B, bitM F x = 1 → p < x := by
      intro x hx hFx
      exact ((hDbits x hx).mp (hfiber x hx hFx).1).2
    have hstar : ∀ x < B, bitM F x = 1 → pairColor C p x = i := by
      intro x hx hFx
      exact (hrow x hx).symm.trans (hfiber x hx hFx).2
    rcases (lt_two_iff i).mp hi with hi0 | hi1
    · have huPos : 0 < u := lt_of_le_of_ne zero_le (Ne.symm hu0)
      obtain ⟨d, hd⟩ := exists_add_of_le
        (show (1 : M) ≤ u by simpa only [zero_add] using add_one_le_iff.mpr huPos)
      have hdu : u = d + 1 := by simpa only [add_comm] using hd
      have hdBound : d ≤ a₀ := le_trans
        (by rw [hdu]; exact le_add_of_nonneg_right zero_le) hu
      have hdv : d + v = t := add_right_cancel
        (show (d + v) + 1 = t + 1 by
          simpa only [hdu, add_assoc, add_comm, add_left_comm] using hsumEq)
      have hsizeF : exp2 (2 * (d + v)) ≤ cardMask B F := by
        rw [hdv, hcardF]
      rcases ht d hdBound v hv (le_of_eq hdv) F hF hsizeF with hhom | hhom
      · left
        simpa only [hdu] using hhom.extend_least hI0 hsub hp hpA hgreater
          (fun x hx hFx ↦ (hstar x hx hFx).trans hi0)
      · exact Or.inr (hhom.mono hsub)
    · have hvPos : 0 < v := lt_of_le_of_ne zero_le (Ne.symm hv0)
      obtain ⟨d, hd⟩ := exists_add_of_le
        (show (1 : M) ≤ v by simpa only [zero_add] using add_one_le_iff.mpr hvPos)
      have hdv : v = d + 1 := by simpa only [add_comm] using hd
      have hdBound : d ≤ a₁ := le_trans
        (by rw [hdv]; exact le_add_of_nonneg_right zero_le) hv
      have hud : u + d = t := add_right_cancel
        (show (u + d) + 1 = t + 1 by
          simpa only [hdv, add_assoc] using hsumEq)
      have hsizeF : exp2 (2 * (u + d)) ≤ cardMask B F := by
        rw [hud, hcardF]
      rcases ht u hu d hdBound (le_of_eq hud) F hF hsizeF with hhom | hhom
      · exact Or.inl (hhom.mono hsub)
      · right
        simpa only [hdv] using hhom.extend_least hI0 hsub hp hpA hgreater
          (fun x hx hFx ↦ (hstar x hx hFx).trans hi1)
  exact (delta0_pairRamseyPredicate hI0 B C a₀ a₁).induction hI0 hbase hstep

theorem coded_ramsey_pairs_asymmetric (hI0 : ModelsISigma 0 M ∅)
    (B C A a₀ a₁ : M) (hA : A < exp2 B)
    (hsize : exp2 (2 * (a₀ + a₁)) ≤ cardMask B A) :
    HasHomogeneousMask B C A a₀ 0 ∨ HasHomogeneousMask B C A a₁ 1 :=
  pairRamseyPredicate_all hI0 B C a₀ a₁ (a₀ + a₁)
    a₀ le_rfl a₁ le_rfl le_rfl A hA hsize

theorem coded_ramsey_pairs (hI0 : ModelsISigma 0 M ∅) (C a : M) :
    ∃ i < 2, ∃ H < exp2 (exp2 (4 * a)),
      cardMask (exp2 (4 * a)) H = a ∧
      PairHomogeneous (exp2 (4 * a)) H C i := by
  obtain ⟨A, hA, hcardA, _hAbits⟩ := exists_full_mask hI0 (exp2 (4 * a))
  have hsize : exp2 (2 * (a + a)) ≤ cardMask (exp2 (4 * a)) A := by
    rw [hcardA]
    exact le_of_eq (congrArg exp2 (by ring))
  rcases coded_ramsey_pairs_asymmetric hI0 (exp2 (4 * a)) C A a a hA hsize
      with hhom | hhom
  · obtain ⟨H, hH, hcardH, _hsub, hcol⟩ := hhom
    exact ⟨0, ExpArith.two_pos, H, hH, hcardH, hcol⟩
  · obtain ⟨H, hH, hcardH, _hsub, hcol⟩ := hhom
    exact ⟨1, one_lt_two, H, hH, hcardH, hcol⟩

end Pigeonhole_Principle
