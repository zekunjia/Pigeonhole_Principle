module

public import Pigeonhole_Principle.CodedWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem coded_enumeration_covers (hI0 : ModelsISigma 0 M ∅) (B A c : M)
    (hc : ∀ i < cardMask B A, seqAt B c i < B ∧
      bitM A (seqAt B c i) = 1 ∧ cardMask (seqAt B c i) A = i) :
    ∀ x < B, bitM A x = 1 → ∃ i < cardMask B A, seqAt B c i = x := by
  intro x hx hbit
  have hr := cardMask_lt_of_bit hI0 hx hbit
  refine ⟨cardMask x A, hr, ?_⟩
  obtain ⟨_, hmem, heq⟩ := hc (cardMask x A) hr
  rcases lt_trichotomy (seqAt B c (cardMask x A)) x with hlt | he | hgt
  · have h := cardMask_lt_of_bit hI0 hlt hmem
    rw [heq] at h
    exact (lt_irrefl _ h).elim
  · exact he
  · have h := cardMask_lt_of_bit hI0 hgt hbit
    rw [heq] at h
    exact (lt_irrefl _ h).elim

theorem cardMask_mPair_image (hI0 : ModelsISigma 0 M ∅) (B A L D : M)
    (hbound : ∀ x < B, mPair x 0 < L)
    (himage : ∀ p < L, bitM D p = 1 ↔
      ∃ x < B, bitM A x = 1 ∧ mPair x 0 = p) :
    cardMask L D = cardMask B A := by
  obtain ⟨c, _, hc, hinc⟩ := exists_coded_enumeration hI0 B A (cardMask B A) le_rfl
  have hcover := coded_enumeration_covers hI0 B A c hc
  have hf : Delta0Function (fun v : Fin 1 → M ↦ mPair (seqAt B c (v 0)) 0) :=
    Delta0Function.pair hI0
      (Delta0Function.seq hI0 (.const B) (.const c) (.var 0)) (.const 0)
  obtain ⟨d, _, hd⟩ := hf.exists_seq_code hI0 L (cardMask B A)
    (fun i hi ↦ lt_trans (hbound _ (hc i hi).1) (ExpArith.lt_exp2 L))
  simp only [Matrix.cons_val_zero] at hd
  apply cardMask_coded_image hI0 L D L d (cardMask B A)
  · intro i hi
    rw [hd i hi]
    exact hbound _ (hc i hi).1
  · intro i j hij hj
    rw [hd i (lt_trans hij hj), hd j hj]
    exact mPair_strictMono_left hI0 0 (hinc i j hij hj)
  · intro p hp
    rw [himage p hp]
    constructor
    · rintro ⟨x, hx, hbit, hxp⟩
      obtain ⟨i, hi, hix⟩ := hcover x hx hbit
      exact ⟨i, hi, by rw [hd i hi, hix, hxp]⟩
    · rintro ⟨i, hi, hip⟩
      exact ⟨seqAt B c i, (hc i hi).1, (hc i hi).2.1, by rwa [hd i hi] at hip⟩

namespace CodedWeight

variable {B A : M}

theorem norm_eq_card_of_unit (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A)
    (hu : ∀ x < B, μ.value x = 1) : μ.norm = cardMask B A := by
  apply cardMask_mPair_image hI0 B A μ.copyBound μ.copies
  · intro x hx
    exact mPair_lt_weightCopyBound hI0 hx (exp2_pos μ.width)
  · intro p hp
    rw [μ.copies_spec p hp]
    constructor
    · rintro ⟨hx, hmem, hj⟩
      have hu' : seqAt μ.width μ.row (mUnpair1 p) = 1 := hu _ hx
      rw [hu'] at hj
      have hj0 : mUnpair2 p = 0 := le_antisymm
        (lt_add_one_iff.mp (by simpa only [zero_add] using hj)) zero_le
      refine ⟨mUnpair1 p, hx, hmem, ?_⟩
      rw [← hj0]
      exact mPair_mUnpair hI0 p
    · rintro ⟨x, hx, hmem, hxp⟩
      rw [← hxp, weightCopy_pair_iff hI0]
      refine ⟨hx, hmem, ?_⟩
      change 0 < μ.value x
      rw [hu x hx]
      exact zero_lt_one

theorem exists_unit (hI0 : ModelsISigma 0 M ∅) (B A : M) :
    ∃ μ : CodedWeight B A, (∀ x < B, μ.value x = 1) ∧ μ.norm = cardMask B A := by
  obtain ⟨c, hc, hs⟩ := (Delta0Function.const (n := 1) (1 : M)).exists_seq_code
    hI0 1 B (fun _ _ ↦ by rw [exp2_one]; exact one_lt_two)
  let μ := CodedWeight.ofRow hI0 B A 1 c hc
  have hu : ∀ x < B, μ.value x = 1 := by
    intro x hx
    exact hs x hx
  exact ⟨μ, hu, μ.norm_eq_card_of_unit hI0 hu⟩

end CodedWeight

end Pigeonhole_Principle
