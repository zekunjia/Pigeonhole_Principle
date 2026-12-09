module

public import Pigeonhole_Principle.BinomialCoding
public import Pigeonhole_Principle.PairSetExtension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem HasHomogeneousMask.one (hI0 : ModelsISigma 0 M ∅)
    (B C A i : M) (hpos : 0 < cardMask B A) :
    HasHomogeneousMask B C A 1 i := by
  obtain ⟨x, hx, hxA, _hxc⟩ := exists_bit_at_rank hI0 B A 0 hpos
  have hempty (t : M) (h : bitM (0 : M) t = 1) : False :=
    zero_ne_one ((bitM_zero t).symm.trans h)
  have h := (HasHomogeneousMask.zero hI0 B C 0 i).extend_least hI0
    (fun t _ht hbit ↦ (hempty t hbit).elim) hx hxA
    (fun t _ht hbit ↦ (hempty t hbit).elim)
    (fun t _ht hbit ↦ (hempty t hbit).elim)
  simpa only [zero_add] using h

def BinomialPairRamseyPredicate (B C a₀ a₁ t : M) : Prop :=
  ∀ u ≤ a₀, ∀ v ≤ a₁, u + v ≤ t →
    ∀ A < exp2 B, binomialM (u + v) u ≤ cardMask B A →
      HasHomogeneousMask B C A (u + 1) 0 ∨ HasHomogeneousMask B C A (v + 1) 1

theorem delta0_binomialPairRamseyPredicate (hI0 : ModelsISigma 0 M ∅)
    (B C a₀ a₁ : M) :
    Delta0Definable (fun w : Fin 1 → M ↦ BinomialPairRamseyPredicate B C a₀ a₁ (w 0)) := by
  have hleft : Delta0Definable (fun w : Fin 4 → M ↦
      HasHomogeneousMask B C (w 3) (w 1 + 1) 0) :=
    (delta0_hasHomogeneousMask hI0 B C).comp
      ![(fun w : Fin 4 → M ↦ w 3), (fun w ↦ w 1 + 1), (fun _ ↦ 0)]
      (by intro i; fin_cases i; exact .var 3; exact (Delta0Function.var 1).add (.const 1); exact .const 0)
  have hright : Delta0Definable (fun w : Fin 4 → M ↦
      HasHomogeneousMask B C (w 3) (w 2 + 1) 1) :=
    (delta0_hasHomogeneousMask hI0 B C).comp
      ![(fun w : Fin 4 → M ↦ w 3), (fun w ↦ w 2 + 1), (fun _ ↦ 1)]
      (by intro i; fin_cases i; exact .var 3; exact (Delta0Function.var 2).add (.const 1); exact .const 1)
  have hsize : Delta0Definable (fun w : Fin 4 → M ↦
      binomialM (w 1 + w 2) (w 1) ≤ cardMask B (w 3)) :=
    (Delta0Function.binomialM hI0 ((Delta0Function.var 1).add (.var 2)) (.var 1)).le
      (Delta0Function.card hI0 (.const B) (.var 3))
  have hA := (hsize.imp (hleft.or hright)).bounded_all (TermDefinable.const (exp2 B))
  have hsum : Delta0Definable (fun w : Fin 3 → M ↦ w 1 + w 2 ≤ w 0) :=
    ((Delta0Function.var 1).add (.var 2)).le (.var 0)
  have h := (((hsum.imp hA).bounded_all (TermDefinable.const (a₁ + 1))).bounded_all
    (TermDefinable.const (a₀ + 1)))
  exact h.congr (fun w ↦ by
    change (∀ u < a₀ + 1, ∀ v < a₁ + 1, u + v ≤ w 0 →
      ∀ A < exp2 B, binomialM (u + v) u ≤ cardMask B A →
        HasHomogeneousMask B C A (u + 1) 0 ∨
          HasHomogeneousMask B C A (v + 1) 1) ↔ _
    simp only [BinomialPairRamseyPredicate, lt_add_one_iff])

theorem exists_pairColor_partition (hI0 : ModelsISigma 0 M ∅) (B C D p : M) :
    ∃ E₀ < exp2 B, ∃ E₁ < exp2 B,
      (∀ x < B, bitM E₀ x = 1 ↔ bitM D x = 1 ∧ pairColor C p x = 0) ∧
      (∀ x < B, bitM E₁ x = 1 ↔ bitM D x = 1 ∧ pairColor C p x = 1) ∧
      cardMask B E₀ + cardMask B E₁ = cardMask B D := by
  have hdef (i : M) : Delta0Definable (fun w : Fin 1 → M ↦
      bitM D (w 0) = 1 ∧ pairColor C p (w 0) = i) :=
    ((Delta0Function.bit hI0 (.const D) (.var 0)).eq (.const 1)).and
      ((pairColor_row_delta0Function hI0 C p).eq (.const i))
  obtain ⟨E₀, hE₀, h₀⟩ := (hdef 0).exists_bitmask hI0 B
  obtain ⟨E₁, hE₁, h₁⟩ := (hdef 1).exists_bitmask hI0 B
  simp only [Matrix.cons_val_zero] at h₀ h₁
  refine ⟨E₀, hE₀, E₁, hE₁, h₀, h₁, ?_⟩
  apply cardMask_partition hI0
  intro x hx
  have hs₀ := h₀ x hx
  have hs₁ := h₁ x hx
  have hc : pairColor C p x = 0 ∨ pairColor C p x = 1 :=
    bitM_eq_zero_or_one hI0 C (mPair p x)
  rcases bitM_eq_zero_or_one hI0 D x with hd | hd <;>
    rcases bitM_eq_zero_or_one hI0 E₀ x with he₀ | he₀ <;>
    rcases bitM_eq_zero_or_one hI0 E₁ x with he₁ | he₁ <;>
    rcases hc with hc | hc <;>
    simp only [hd, he₀, he₁, hc, zero_ne_one, one_ne_zero, eq_self,
      and_true, and_false, iff_true, iff_false, not_true_eq_false, zero_add, add_zero]
      at hs₀ hs₁ ⊢

theorem binomialPairRamseyPredicate_all (hI0 : ModelsISigma 0 M ∅)
    (B C a₀ a₁ : M) : ∀ t, BinomialPairRamseyPredicate B C a₀ a₁ t := by
  have hbase : BinomialPairRamseyPredicate B C a₀ a₁ 0 := by
    intro u _hu v _hv hsum A _hA hsize
    have hu0 : u = 0 := le_antisymm
      (le_trans (le_add_of_nonneg_right zero_le) hsum) zero_le
    have hpos : 0 < cardMask B A := lt_of_lt_of_le
      (binomialM_pos hI0 (le_add_of_nonneg_right zero_le)) hsize
    left
    simpa only [hu0, zero_add] using HasHomogeneousMask.one hI0 B C A 0 hpos
  have hstep : ∀ t, BinomialPairRamseyPredicate B C a₀ a₁ t →
      BinomialPairRamseyPredicate B C a₀ a₁ (t + 1) := by
    intro t ht u hu v hv hsum A hA hsize
    by_cases hsumold : u + v ≤ t
    · exact ht u hu v hv hsumold A hA hsize
    have hpos : 0 < cardMask B A := lt_of_lt_of_le
      (binomialM_pos hI0 (le_add_of_nonneg_right zero_le)) hsize
    by_cases hu0 : u = 0
    · left
      simpa only [hu0, zero_add] using HasHomogeneousMask.one hI0 B C A 0 hpos
    by_cases hv0 : v = 0
    · right
      simpa only [hv0, zero_add] using HasHomogeneousMask.one hI0 B C A 1 hpos
    have hsumEq : u + v = t + 1 :=
      le_antisymm hsum (add_one_le_iff.mpr (lt_of_not_ge hsumold))
    have huPos : 0 < u := lt_of_le_of_ne zero_le (Ne.symm hu0)
    have hvPos : 0 < v := lt_of_le_of_ne zero_le (Ne.symm hv0)
    obtain ⟨d, hd⟩ := exists_add_of_le
      (show (1 : M) ≤ u by simpa only [zero_add] using add_one_le_iff.mpr huPos)
    obtain ⟨e, he⟩ := exists_add_of_le
      (show (1 : M) ≤ v by simpa only [zero_add] using add_one_le_iff.mpr hvPos)
    have hdu : u = d + 1 := by simpa only [add_comm] using hd
    have hev : v = e + 1 := by simpa only [add_comm] using he
    have hdBound : d ≤ a₀ := le_trans
      (by rw [hdu]; exact le_add_of_nonneg_right zero_le) hu
    have heBound : e ≤ a₁ := le_trans
      (by rw [hev]; exact le_add_of_nonneg_right zero_le) hv
    have hdv : d + v = t := add_right_cancel
      (show (d + v) + 1 = t + 1 by
        simpa only [hdu, add_assoc, add_comm, add_left_comm] using hsumEq)
    have hue : u + e = t := add_right_cancel
      (show (u + e) + 1 = t + 1 by
        simpa only [hev, add_assoc] using hsumEq)
    have hpascal : binomialM (u + v) u =
        binomialM (d + v) d + binomialM (u + e) u := by
      calc
        binomialM (u + v) u = binomialM (t + 1) (d + 1) := by rw [hsumEq, hdu]
        _ = binomialM t (d + 1) + binomialM t d := binomialM_succ_succ hI0 t d
        _ = binomialM (d + v) d + binomialM (u + e) u := by rw [hdv, hue, hdu, add_comm]
    obtain ⟨p, hp, hpA, D, _hD, hdel, hDbits⟩ :=
      exists_delete_least_bit hI0 B A hA hpos
    obtain ⟨E₀, hE₀, E₁, hE₁, h₀, h₁, hpart⟩ :=
      exists_pairColor_partition hI0 B C D p
    have hsub₀ : MaskSubset B E₀ A :=
      fun x hx hb ↦ ((hDbits x hx).mp ((h₀ x hx).mp hb).1).1
    have hsub₁ : MaskSubset B E₁ A :=
      fun x hx hb ↦ ((hDbits x hx).mp ((h₁ x hx).mp hb).1).1
    have hgreater₀ : ∀ x < B, bitM E₀ x = 1 → p < x :=
      fun x hx hb ↦ ((hDbits x hx).mp ((h₀ x hx).mp hb).1).2
    have hgreater₁ : ∀ x < B, bitM E₁ x = 1 → p < x :=
      fun x hx hb ↦ ((hDbits x hx).mp ((h₁ x hx).mp hb).1).2
    have hlarge : binomialM (d + v) d ≤ cardMask B E₀ ∨
        binomialM (u + e) u ≤ cardMask B E₁ := by
      by_contra hn
      have hn₀ := not_le.mp (not_or.mp hn).1
      have hn₁ := not_le.mp (not_or.mp hn).2
      have hb := le_trans (add_le_add (add_one_le_iff.mpr hn₀)
        (add_one_le_iff.mpr hn₁)) (by simpa only [hpascal] using hsize)
      rw [← hdel, ← hpart] at hb
      have hr : (cardMask B E₀ + 1) + (cardMask B E₁ + 1) =
          (cardMask B E₀ + cardMask B E₁ + 1) + 1 := by ac_rfl
      rw [hr] at hb
      exact not_le_of_gt (ExpArith.lt_add_one _) hb
    rcases hlarge with hlarge | hlarge
    · rcases ht d hdBound v hv hdv.le E₀ hE₀ hlarge with hhom | hhom
      · left
        simpa only [hdu] using hhom.extend_least hI0 hsub₀ hp hpA hgreater₀
          (fun x hx hb ↦ ((h₀ x hx).mp hb).2)
      · exact Or.inr (hhom.mono hsub₀)
    · rcases ht u hu e heBound hue.le E₁ hE₁ hlarge with hhom | hhom
      · exact Or.inl (hhom.mono hsub₁)
      · right
        simpa only [hev] using hhom.extend_least hI0 hsub₁ hp hpA hgreater₁
          (fun x hx hb ↦ ((h₁ x hx).mp hb).2)
  exact (delta0_binomialPairRamseyPredicate hI0 B C a₀ a₁).induction hI0 hbase hstep

theorem coded_ramsey_pairs_binomial_asymmetric (hI0 : ModelsISigma 0 M ∅)
    (B C A a₀ a₁ : M) (hA : A < exp2 B)
    (hsize : binomialM (a₀ + a₁) a₀ ≤ cardMask B A) :
    HasHomogeneousMask B C A (a₀ + 1) 0 ∨ HasHomogeneousMask B C A (a₁ + 1) 1 :=
  binomialPairRamseyPredicate_all hI0 B C a₀ a₁ (a₀ + a₁)
    a₀ le_rfl a₁ le_rfl le_rfl A hA hsize

theorem coded_ramsey_pairs_binomial_succ (hI0 : ModelsISigma 0 M ∅) (C a : M) :
    ∃ i < 2, ∃ H < exp2 (binomialM (a + a) a),
      cardMask (binomialM (a + a) a) H = a + 1 ∧
      PairHomogeneous (binomialM (a + a) a) H C i := by
  obtain ⟨A, hA, hcardA, _hAbits⟩ := exists_full_mask hI0 (binomialM (a + a) a)
  have hsize : binomialM (a + a) a ≤ cardMask (binomialM (a + a) a) A := hcardA.ge
  rcases coded_ramsey_pairs_binomial_asymmetric hI0 (binomialM (a + a) a) C A a a
      hA hsize with hhom | hhom
  · obtain ⟨H, hH, hcardH, _hsub, hcol⟩ := hhom
    exact ⟨0, ExpArith.two_pos, H, hH, hcardH, hcol⟩
  · obtain ⟨H, hH, hcardH, _hsub, hcol⟩ := hhom
    exact ⟨1, one_lt_two, H, hH, hcardH, hcol⟩

end Pigeonhole_Principle
