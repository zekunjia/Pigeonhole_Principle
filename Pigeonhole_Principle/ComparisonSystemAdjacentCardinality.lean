module

public import Pigeonhole_Principle.ComparisonSystemAdjacentMasks

@[expose] public section

namespace Pigeonhole_Principle.ComparisonAdjacent

open ExpArith

variable {M : Type*} [ExpArith M]

theorem adjacent_mask_card_at (hI0 : ModelsISigma 0 M ∅)
    (s H g L J : M) (hcard : cardMask s H = g + 1)
    (hpairs : ∀ u v : M, u < v → v < s → mPair u v < L)
    (hJ : ∀ p < L, bitM J p = 1 ↔ Adj s H p) :
    cardMask L J = g := by
  obtain ⟨c, _hc, hentry, hinc, himage⟩ := exists_adjacent_enumeration hI0 s H g hcard
  let F : M → M := fun i ↦ mPair (seqAt s c i) (seqAt s c (i + 1))
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    Delta0Function.pair hI0 (.seq hI0 (.const s) (.const c) (.var 0))
      (.seq hI0 (.const s) (.const c) ((Delta0Function.var 0).add (.const 1)))
  have hbound (i : M) (hi : i < g) : F i < L :=
    hpairs _ _ (hinc i (i + 1) (ExpArith.lt_add_one _) (add_lt_add_left hi 1))
      (hentry (i + 1) (add_lt_add_left hi 1)).1
  obtain ⟨d, _hd, hds⟩ := hF.exists_seq_code hI0 L g
    (fun i hi ↦ lt_trans (hbound i hi) (lt_exp2 _))
  simp only [Matrix.cons_val_zero] at hds
  apply cardMask_injective_coded_image hI0 L J L d g
  · intro i hi
    rw [hds i hi]
    exact hbound i hi
  · intro i hi j hj heq
    rw [hds i hi, hds j hj] at heq
    have hfirst := (mPair_injective hI0 heq).1
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (ne_of_lt (hinc i j hij (lt_trans hj (ExpArith.lt_add_one g))) hfirst).elim
    · exact hij
    · exact (ne_of_lt (hinc j i hji (lt_trans hi (ExpArith.lt_add_one g))) hfirst.symm).elim
  · intro p hp
    rw [hJ p hp, himage p]
    constructor
    · rintro ⟨i, hi, hpi⟩
      exact ⟨i, hi, (hds i hi).trans hpi⟩
    · rintro ⟨i, hi, hpi⟩
      exact ⟨i, hi, (hds i hi).symm.trans hpi⟩

theorem adjacent_mask_card (hI0 : ModelsISigma 0 M ∅)
    (s H g J : M) (hcard : cardMask s H = g + 1)
    (hJ : ∀ p < pairIndexBound s, bitM J p = 1 ↔ Adj s H p) :
    cardMask (pairIndexBound s) J = g :=
  adjacent_mask_card_at hI0 s H g (pairIndexBound s) J hcard
    (fun _u _v huv hv ↦ mPair_lt_pairIndexBound hI0 (lt_trans huv hv).le hv.le) hJ

end Pigeonhole_Principle.ComparisonAdjacent
