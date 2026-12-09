module

public import Pigeonhole_Principle.PairRamsey

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def ExponentialPairRamseyPredicate (B C a₀ a₁ t : M) : Prop :=
  ∀ u ≤ a₀, ∀ v ≤ a₁, u + v ≤ t → ∀ A < exp2 B,
    exp2 (u + v) ≤ cardMask B A →
      HasHomogeneousMask B C A u 0 ∨ HasHomogeneousMask B C A v 1

theorem delta0_exponentialPairRamseyPredicate (hI0 : ModelsISigma 0 M ∅) (B C a₀ a₁ : M) :
    Delta0Definable (fun w : Fin 1 → M ↦ ExponentialPairRamseyPredicate B C a₀ a₁ (w 0)) := by
  have hleft : Delta0Definable (fun w : Fin 4 → M ↦ HasHomogeneousMask B C (w 3) (w 1) 0) :=
    (delta0_hasHomogeneousMask hI0 B C).comp
      ![(fun w : Fin 4 → M ↦ w 3), (fun w ↦ w 1), (fun _ ↦ 0)]
      (by intro i; fin_cases i; exact .var 3; exact .var 1; exact .const 0)
  have hright : Delta0Definable (fun w : Fin 4 → M ↦ HasHomogeneousMask B C (w 3) (w 2) 1) :=
    (delta0_hasHomogeneousMask hI0 B C).comp
      ![(fun w : Fin 4 → M ↦ w 3), (fun w ↦ w 2), (fun _ ↦ 1)]
      (by intro i; fin_cases i; exact .var 3; exact .var 2; exact .const 1)
  have hsize : Delta0Definable (fun w : Fin 4 → M ↦
      exp2 (w 1 + w 2) ≤ cardMask B (w 3)) :=
    ((Delta0Function.var 1).add (.var 2)).exp2.le
      (Delta0Function.card hI0 (.const B) (.var 3))
  have hA := (hsize.imp (hleft.or hright)).bounded_all (TermDefinable.const (exp2 B))
  have hsum : Delta0Definable (fun w : Fin 3 → M ↦ w 1 + w 2 ≤ w 0) :=
    ((Delta0Function.var 1).add (.var 2)).le (.var 0)
  have h := (((hsum.imp hA).bounded_all (TermDefinable.const (a₁ + 1))).bounded_all
    (TermDefinable.const (a₀ + 1)))
  exact h.congr (fun w ↦ by
    change (∀ u < a₀ + 1, ∀ v < a₁ + 1, u + v ≤ w 0 →
      ∀ A < exp2 B, exp2 (u + v) ≤ cardMask B A →
        HasHomogeneousMask B C A u 0 ∨ HasHomogeneousMask B C A v 1) ↔ _
    simp only [ExponentialPairRamseyPredicate, lt_add_one_iff])

theorem exponentialPairRamseyPredicate_all (hI0 : ModelsISigma 0 M ∅)
    (B C a₀ a₁ : M) : ∀ t, ExponentialPairRamseyPredicate B C a₀ a₁ t := by
  have hbase : ExponentialPairRamseyPredicate B C a₀ a₁ 0 := by
    intro u _hu v _hv hsum A _hA _hsize
    have hu0 : u = 0 := le_antisymm
      (le_trans (le_add_of_nonneg_right zero_le) hsum) zero_le
    left
    simpa only [hu0] using HasHomogeneousMask.zero hI0 B C A 0
  have hstep : ∀ t, ExponentialPairRamseyPredicate B C a₀ a₁ t →
      ExponentialPairRamseyPredicate B C a₀ a₁ (t + 1) := by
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
    have hge : (1 : M) ≤ exp2 t := by
      simpa only [zero_add] using add_one_le_iff.mpr (exp2_pos t)
    obtain ⟨q, hq⟩ := exists_add_of_le hge
    have heq : exp2 t = q + 1 := by simpa only [add_comm] using hq
    have hsizeD : 2 * q + 1 ≤ cardMask B D := by
      apply (add_le_add_iff_right (1 : M)).mp
      calc
        2 * q + 1 + 1 = 2 * exp2 t := by rw [heq]; ring
        _ = exp2 (t + 1) := (exp2_succ_eq_two_mul t).symm
        _ ≤ cardMask B D + 1 := by rw [hdel]; simpa only [hsumEq] using hsize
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
      exists_monochromatic_subset hI0 B D 1 r 2 q hsizeD hcolor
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
      have hsizeF : exp2 (d + v) ≤ cardMask B F := by
        rw [hdv, hcardF, heq]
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
      have hsizeF : exp2 (u + d) ≤ cardMask B F := by
        rw [hud, hcardF, heq]
      rcases ht u hu d hdBound (le_of_eq hud) F hF hsizeF with hhom | hhom
      · exact Or.inl (hhom.mono hsub)
      · right
        simpa only [hdv] using hhom.extend_least hI0 hsub hp hpA hgreater
          (fun x hx hFx ↦ (hstar x hx hFx).trans hi1)
  exact (delta0_exponentialPairRamseyPredicate hI0 B C a₀ a₁).induction hI0 hbase hstep

theorem coded_ramsey_pairs_exponential (hI0 : ModelsISigma 0 M ∅)
    (B C A a : M) (hA : A < exp2 B) (hsize : exp2 (2 * a) ≤ cardMask B A) :
    ∃ i < 2, HasHomogeneousMask B C A a i := by
  have hs : exp2 (a + a) ≤ cardMask B A := by simpa only [two_mul] using hsize
  rcases exponentialPairRamseyPredicate_all hI0 B C a a (a + a)
      a le_rfl a le_rfl le_rfl A hA hs with h | h
  · exact ⟨0, ExpArith.two_pos, h⟩
  · exact ⟨1, one_lt_two, h⟩

theorem coded_ramsey_pairs_erTwo (hI0 : ModelsISigma 0 M ∅)
    (B C A a : M) (ha : 1 ≤ a) (hA : A < exp2 B)
    (hsize : a * exp2 (2 * a) ≤ cardMask B A) :
    ∃ i < 2, HasHomogeneousMask B C A a i := by
  apply coded_ramsey_pairs_exponential hI0 B C A a hA
  have hbound : exp2 (2 * a) ≤ a * exp2 (2 * a) := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right ha (zero_le : (0 : M) ≤ exp2 (2 * a)))
  exact hbound.trans hsize

end Pigeonhole_Principle
