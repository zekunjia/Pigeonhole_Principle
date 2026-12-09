module

public import Pigeonhole_Principle.InjectiveCodedImages
public import Pigeonhole_Principle.CardinalPartitions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace BalancedSubset

theorem exists_submask_card (hI0 : ModelsISigma 0 M ∅) (B A t : M)
    (ht : t ≤ cardMask B A) :
    ∃ D < exp2 B, cardMask B D = t ∧
      ∀ x < B, bitM D x = 1 → bitM A x = 1 := by
  obtain ⟨c, _hc, hentry, hinc⟩ := exists_coded_enumeration hI0 B A t ht
  have hp : Delta0Definable (fun w : Fin 1 → M ↦
      ∃ i < t, seqAt B c i = w 0) := by
    have he : Delta0Definable (fun w : Fin 2 → M ↦ seqAt B c (w 1) = w 0) :=
      (Delta0Function.seq hI0 (.const B) (.const c) (.var 1)).eq (.var 0)
    exact (he.bounded_ex (.const t)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨D, hD, hDs⟩ := hp.exists_bitmask hI0 B
  refine ⟨D, hD, ?_, ?_⟩
  · exact cardMask_coded_image hI0 B D B c t (fun i hi ↦ (hentry i hi).1)
      hinc hDs
  · intro x hx hbit
    obtain ⟨i, hi, hix⟩ := (hDs x hx).mp hbit
    have hix' : seqAt B c i = x := hix
    exact hix' ▸ (hentry i hi).2.1

theorem exists_complement (hI0 : ModelsISigma 0 M ∅) (B A : M) :
    ∃ D < exp2 B,
      (∀ x < B, bitM D x = 1 ↔ bitM A x ≠ 1) ∧
      cardMask B A + cardMask B D = B := by
  have hp : Delta0Definable (fun w : Fin 1 → M ↦ bitM A (w 0) ≠ 1) :=
    ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1)).not
  obtain ⟨D, hD, hDs⟩ := hp.exists_bitmask hI0 B
  obtain ⟨F, _hF, hFc, hFs⟩ := exists_full_mask hI0 B
  refine ⟨D, hD, hDs, ?_⟩
  refine (cardMask_partition hI0 B F A D ?_).trans hFc
  intro x hx
  have hd := hDs x hx
  have hf := hFs x hx
  rcases bitM_eq_zero_or_one hI0 A x with ha | ha <;>
    rcases bitM_eq_zero_or_one hI0 D x with hb | hb <;> simp_all

structure Family (h : M) where
  size : M
  rows : M
  rows_lt : rows < exp2 (exp2 (2 * h) * size)
  entry_bound : ∀ e < size, seqAt (exp2 (2 * h)) rows e < exp2 (2 * h)
  entry_card : ∀ e < size, cardMask (2 * h) (seqAt (exp2 (2 * h)) rows e) = h
  covers : ∀ A < exp2 (2 * h), cardMask (2 * h) A = h →
    ∃ e < size, seqAt (exp2 (2 * h)) rows e = A
  size_two : 2 ≤ size

namespace Family

noncomputable def entry {h : M} (F : Family h) (e : M) : M :=
  seqAt (exp2 (2 * h)) F.rows e

theorem entry_definable (hI0 : ModelsISigma 0 M ∅) {h : M} (F : Family h) :
    Delta0Function (fun w : Fin 1 → M ↦ F.entry (w 0)) :=
  .seq hI0 (.const (exp2 (2 * h))) (.const F.rows) (.var 0)

theorem exists_missed (hI0 : ModelsISigma 0 M ∅) {h : M} (F : Family h)
    (J : M) (hJ : cardMask (2 * h) J ≤ h) :
    ∃ e < F.size, ∀ x < 2 * h, bitM (F.entry e) x = 1 → bitM J x ≠ 1 := by
  obtain ⟨C, _hC, hCs, hCc⟩ := exists_complement hI0 (2 * h) J
  have hlarge : h ≤ cardMask (2 * h) C := by
    by_contra hn
    have hs := add_lt_add_of_le_of_lt hJ (not_le.mp hn)
    rw [hCc, ← two_mul] at hs
    exact lt_irrefl _ hs
  obtain ⟨A, hA, hAc, hAs⟩ := exists_submask_card hI0 (2 * h) C h hlarge
  obtain ⟨e, he, heA⟩ := F.covers A hA hAc
  refine ⟨e, he, ?_⟩
  intro x hx hbit
  apply (hCs x hx).mp
  apply hAs x hx
  simpa only [entry, heA] using hbit

end Family

theorem exists_family (hI0 : ModelsISigma 0 M ∅) (h : M) (hh : 0 < h) :
    Nonempty (Family h) := by
  let L := exp2 (2 * h)
  have hp : Delta0Definable (fun w : Fin 1 → M ↦ cardMask (2 * h) (w 0) = h) :=
    (Delta0Function.card hI0 (.const (2 * h)) (.var 0)).eq (.const h)
  obtain ⟨A, _hA, hAs⟩ := hp.exists_bitmask hI0 L
  let g := cardMask L A
  obtain ⟨c, hc, hentry, _hinc⟩ := exists_coded_enumeration hI0 L A g le_rfl
  have hcover := coded_enumeration_covers hI0 L A c hentry
  have hbalanced (i : M) (hi : i < g) : cardMask (2 * h) (seqAt L c i) = h :=
    (hAs _ (hentry i hi).1).mp (hentry i hi).2.1
  have hsurj (D : M) (hD : D < L) (hDc : cardMask (2 * h) D = h) :
      ∃ i < g, seqAt L c i = D := hcover D hD ((hAs D hD).mpr hDc)
  obtain ⟨U, _hU, hUc, _hUs⟩ := exists_full_mask hI0 (2 * h)
  have hlarge : h ≤ cardMask (2 * h) U := by rw [hUc, two_mul]; exact le_self_add
  obtain ⟨D, hD, hDc, _hDs⟩ := exists_submask_card hI0 (2 * h) U h hlarge
  obtain ⟨E, hE, hEs, hEc⟩ := exists_complement hI0 (2 * h) D
  have hEc' : cardMask (2 * h) E = h := by
    apply add_left_cancel (a := h)
    rw [hDc] at hEc
    simpa only [two_mul] using hEc
  have hDE : D ≠ E := by
    intro heq
    obtain ⟨x, hx, hDx, _⟩ := exists_bit_at_rank hI0 (2 * h) D 0 (hDc.symm ▸ hh)
    exact ((hEs x hx).mp (heq ▸ hDx)) hDx
  obtain ⟨i, hi, hiD⟩ := hsurj D hD hDc
  obtain ⟨j, hj, hjE⟩ := hsurj E hE hEc'
  have hg : 2 ≤ g := by
    by_contra hn
    have hg1 : g ≤ 1 := lt_add_one_iff.mp (by simpa only [one_add_one_eq_two] using not_le.mp hn)
    have hi0 : i = 0 := le_antisymm
      (lt_add_one_iff.mp (by simpa only [zero_add] using lt_of_lt_of_le hi hg1)) zero_le
    have hj0 : j = 0 := le_antisymm
      (lt_add_one_iff.mp (by simpa only [zero_add] using lt_of_lt_of_le hj hg1)) zero_le
    exact hDE (hiD.symm.trans (by simpa only [hi0, hj0] using hjE))
  exact ⟨⟨g, c, hc, fun e he ↦ (hentry e he).1, hbalanced, hsurj, hg⟩⟩

end BalancedSubset

end Pigeonhole_Principle
