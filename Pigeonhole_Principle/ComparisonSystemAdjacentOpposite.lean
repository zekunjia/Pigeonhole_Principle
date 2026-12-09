module

public import Pigeonhole_Principle.ComparisonSystemAdjacentCardinality
public import Pigeonhole_Principle.ComparisonSystemAdjacentCrossings
public import Pigeonhole_Principle.DefinableCardinality
public import Pigeonhole_Principle.PresentedColorings
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle.PartitionSystem

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M] (P : PartitionSystem n M)

theorem exists_opposite_resolved_adjacent
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (b B H R E i : M) (hwidth : P.WidthAtMost (b + 1))
    (hcard : cardMask P.size H = 2 * b + 1)
    (hR : P.system.IsRemaining B R)
    (hE : ∀ p < P.system.bound, bitM E p = 1 ↔
      bitM R p = 1 ∧ ComparisonAdjacent.Adj P.size H p)
    (hsmall : cardMask P.system.bound E < b) (hi : i < 2) :
    ∃ u v : M, u < v ∧ v < P.size ∧ bitM H u = 1 ∧ bitM H v = 1 ∧
      ¬ P.Cutoff B u v ∧
      ComparisonFormula.RawColor P.system.formula P.system.values P.size u v (otherColor i) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨c, _hc, hentry, hinc, _himage⟩ :=
    ComparisonAdjacent.exists_adjacent_enumeration hI0 P.size H (2 * b) hcard
  by_contra hno
  have hcolors : ∀ j < 2 * b,
      ¬ P.Cutoff B (seqAt P.size c j) (seqAt P.size c (j + 1)) →
      ComparisonFormula.RawColor P.system.formula P.system.values P.size
        (seqAt P.size c j) (seqAt P.size c (j + 1)) i := by
    intro j hj hsep
    have hj0 : j < 2 * b + 1 := lt_trans hj (ExpArith.lt_add_one _)
    have hj1 : j + 1 < 2 * b + 1 := add_lt_add_left hj 1
    have hlt := hinc j (j + 1) (ExpArith.lt_add_one _) hj1
    obtain ⟨k, hk, _huniq⟩ := P.rawColor_total_unique hI hT hlt (hentry _ hj1).1
    have heither : k = i ∨ k = otherColor i := by
      rcases eq_zero_or_one_of_lt_two hi with rfl | rfl <;>
        rcases eq_zero_or_one_of_lt_two hk.1 with rfl | rfl <;> simp [otherColor]
    rcases heither with heq | heq
    · simpa only [heq] using hk.2
    · exact (hno ⟨seqAt P.size c j, seqAt P.size c (j + 1), hlt,
        (hentry _ hj1).1, (hentry _ hj0).2.1, (hentry _ hj1).2.1, hsep,
        by simpa only [heq] using hk.2⟩).elim
  obtain ⟨D, _hD, hDs, hDcard⟩ := P.resolved_crossings_of_one_color hI hT B b
    P.size c (2 * b) i hwidth hi
    (fun j hj ↦ (hentry j (lt_add_one_iff.mpr hj)).1)
    (fun j hj ↦ hinc j (j + 1) (ExpArith.lt_add_one _) (add_lt_add_left hj 1)) hcolors
  obtain ⟨T, _hT, hTs⟩ :=
    (((Delta0Function.bit hI0 (.const D) (.var 0)).eq (.const 1)).not).exists_bitmask hI0 (2 * b)
  obtain ⟨A, _hA, hAcard, hAbits⟩ := exists_full_mask hI0 (2 * b)
  have hpart : cardMask (2 * b) D + cardMask (2 * b) T = 2 * b := by
    apply Eq.trans _ hAcard
    apply cardMask_partition hI0
    intro j hj
    have hDbit := bitM_eq_zero_or_one hI0 D j
    have hTbit := bitM_eq_zero_or_one hI0 T j
    have hTspec := hTs j hj
    have hAbit := hAbits j hj
    rcases hDbit with hd | hd <;> rcases hTbit with ht | ht <;> simp_all
  let F : M → M := fun j ↦ mPair (seqAt P.size c j) (seqAt P.size c (j + 1))
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    Delta0Function.pair hI0 (.seq hI0 (.const P.size) (.const c) (.var 0))
      (.seq hI0 (.const P.size) (.const c) ((Delta0Function.var 0).add (.const 1)))
  have hFmem (j : M) (hj : j < 2 * b) : P.system.Mem (F j) :=
    (P.domain_iff _).mpr ⟨seqAt P.size c j, seqAt P.size c (j + 1),
      hinc j (j + 1) (ExpArith.lt_add_one _) (add_lt_add_left hj 1),
      (hentry _ (add_lt_add_left hj 1)).1, rfl⟩
  have hTle : cardMask (2 * b) T ≤ cardMask P.system.bound E := by
    apply cardMask_le_of_definable_injection hI0 (2 * b) T P.system.bound E F hF
    · exact fun j hj _hbit ↦ (hFmem j hj).1
    · intro j hj hbit
      have hmem := hFmem j hj
      have hcut : P.Cutoff B (seqAt P.size c j) (seqAt P.size c (j + 1)) := by
        by_contra hn
        exact (hTs j hj).mp hbit ((hDs j hj).mpr hn)
      have hlt := hinc j (j + 1) (ExpArith.lt_add_one _) (add_lt_add_left hj 1)
      have hnone : ¬ ∃ z < B, P.system.Rel (F j) z := by
        rcases (P.system.cutoff_iff B _ _).mp hcut with heq | hn
        · exact (ne_of_lt hlt heq).elim
        · simpa only [unorderedPair_of_le hlt.le, F] using hn
      exact (hE _ hmem.1).mpr ⟨(hR.2 _ hmem.1).mpr ⟨hmem.2, hnone⟩,
        ComparisonAdjacent.adjacent_of_enumeration hI0 P.size H (2 * b) c hentry hinc hj⟩
    · intro j hj _hbit k hk _hkbit heq
      have hfirst := (mPair_injective hI0 heq).1
      rcases lt_trichotomy j k with hjk | hjk | hkj
      · exact (ne_of_lt (hinc j k hjk (lt_trans hk (ExpArith.lt_add_one _))) hfirst).elim
      · exact hjk
      · exact (ne_of_lt (hinc k j hkj (lt_trans hj (ExpArith.lt_add_one _))) hfirst.symm).elim
  have hTsmall : cardMask (2 * b) T < b := lt_of_le_of_lt hTle hsmall
  have hsum : cardMask (2 * b) D + cardMask (2 * b) T < 2 * b := by
    calc
      cardMask (2 * b) D + cardMask (2 * b) T ≤ b + cardMask (2 * b) T :=
        add_le_add_left hDcard _
      _ < b + b := add_lt_add_right hTsmall b
      _ = 2 * b := (two_mul b).symm
  rw [hpart] at hsum
  exact lt_irrefl _ hsum

end Pigeonhole_Principle.PartitionSystem
