module

public import Pigeonhole_Principle.BitmaskFunction
public import Pigeonhole_Principle.InjectiveCodedImages
public import Pigeonhole_Principle.PartitionPairCoding

@[expose] public section

namespace Pigeonhole_Principle.ComparisonAdjacent

open ExpArith

variable {M : Type*} [ExpArith M]

def Adj (s H p : M) : Prop :=
  mUnpair1 p < mUnpair2 p ∧ mUnpair2 p < s ∧
    bitM H (mUnpair1 p) = 1 ∧ bitM H (mUnpair2 p) = 1 ∧
      ∀ x < s, mUnpair1 p < x → x < mUnpair2 p → bitM H x ≠ 1

theorem adj_pair_iff (hI0 : ModelsISigma 0 M ∅) (s H u v : M) :
    Adj s H (mPair u v) ↔ u < v ∧ v < s ∧ bitM H u = 1 ∧ bitM H v = 1 ∧
      ∀ x < s, u < x → x < v → bitM H x ≠ 1 := by
  simp only [Adj, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem delta0_adj (hI0 : ModelsISigma 0 M ∅) (s : M) :
    Delta0Definable (fun v : Fin 2 → M ↦ Adj s (v 0) (v 1)) := by
  have hall : Delta0Definable (fun v : Fin 2 → M ↦
      ∀ x < s, mUnpair1 (v 1) < x → x < mUnpair2 (v 1) → bitM (v 0) x ≠ 1) :=
    (((Delta0Function.unpairLeft hI0 (.var 1)).lt (.var 2)).imp
      (((Delta0Function.var 2).lt (.unpairRight hI0 (.var 1))).imp
        (((Delta0Function.bit hI0 (.var 0) (.var 2)).eq (.const 1)).not))).bounded_all (.const s)
  exact ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.unpairRight hI0 (.var 1))).and
    (((Delta0Function.unpairRight hI0 (.var 1)).lt (.const s)).and
      (((Delta0Function.bit hI0 (.var 0) (.unpairLeft hI0 (.var 1))).eq (.const 1)).and
        (((Delta0Function.bit hI0 (.var 0) (.unpairRight hI0 (.var 1))).eq (.const 1)).and hall)))

theorem exists_adjacent_masks (hI0 : ModelsISigma 0 M ∅) (s : M) :
    ∃ J : M → M, Delta0Function (fun v : Fin 1 → M ↦ J (v 0)) ∧
      (∀ H, J H < exp2 (pairIndexBound s)) ∧
      ∀ H p, p < pairIndexBound s → (bitM (J H) p = 1 ↔ Adj s H p) := by
  obtain ⟨f, hf, hfb, hfs⟩ := (delta0_adj hI0 s).exists_bitmask_function hI0 (pairIndexBound s)
  refine ⟨fun H ↦ f ![H], ?_, fun H ↦ hfb ![H], fun H p hp ↦ ?_⟩
  · refine hf.congr fun v ↦ congrArg f ?_
    ext i
    fin_cases i
    rfl
  · simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hfs ![H] p hp

theorem adjacent_of_enumeration (hI0 : ModelsISigma 0 M ∅)
    (s H g c : M)
    (hentry : ∀ i < g + 1, seqAt s c i < s ∧ bitM H (seqAt s c i) = 1 ∧
      cardMask (seqAt s c i) H = i)
    (hinc : ∀ i j : M, i < j → j < g + 1 → seqAt s c i < seqAt s c j)
    {i : M} (hi : i < g) :
    Adj s H (mPair (seqAt s c i) (seqAt s c (i + 1))) := by
  have hi0 : i < g + 1 := lt_trans hi (ExpArith.lt_add_one _)
  have hi1 : i + 1 < g + 1 := add_lt_add_left hi 1
  apply (adj_pair_iff hI0 s H _ _).mpr
  refine ⟨hinc i (i + 1) (ExpArith.lt_add_one i) hi1,
    (hentry _ hi1).1, (hentry _ hi0).2.1, (hentry _ hi1).2.1, ?_⟩
  intro x _hx hux hxv hbit
  have hlo := cardMask_lt_of_bit hI0 hux (hentry _ hi0).2.1
  have hhi := cardMask_lt_of_bit hI0 hxv hbit
  rw [(hentry _ hi0).2.2] at hlo
  rw [(hentry _ hi1).2.2] at hhi
  exact not_lt_of_ge (lt_add_one_iff.mp hhi) hlo

theorem adjacent_iff_enumeration (hI0 : ModelsISigma 0 M ∅)
    (s H g c : M) (hcard : cardMask s H = g + 1)
    (hentry : ∀ i < g + 1, seqAt s c i < s ∧ bitM H (seqAt s c i) = 1 ∧
      cardMask (seqAt s c i) H = i)
    (hinc : ∀ i j : M, i < j → j < g + 1 → seqAt s c i < seqAt s c j)
    (p : M) :
    Adj s H p ↔ ∃ i < g, mPair (seqAt s c i) (seqAt s c (i + 1)) = p := by
  constructor
  · intro h
    have hcover := coded_enumeration_covers hI0 s H c (by simpa only [hcard] using hentry)
    obtain ⟨i, hi, hiu⟩ := hcover (mUnpair1 p) (lt_trans h.1 h.2.1) h.2.2.1
    obtain ⟨j, hj, hjv⟩ := hcover (mUnpair2 p) h.2.1 h.2.2.2.1
    rw [hcard] at hi hj
    have hij : i < j := by
      have hr := cardMask_lt_of_bit hI0 h.1 h.2.2.1
      rw [← hiu, ← hjv, (hentry i hi).2.2, (hentry j hj).2.2] at hr
      exact hr
    have hji : j ≤ i + 1 := by
      by_contra hn
      have hij' : i + 1 < j := lt_of_not_ge hn
      have hi1 : i + 1 < g + 1 := lt_trans hij' hj
      have hleft : mUnpair1 p < seqAt s c (i + 1) := by
        rw [← hiu]
        exact hinc i (i + 1) (ExpArith.lt_add_one _) hi1
      have hright : seqAt s c (i + 1) < mUnpair2 p := by
        rw [← hjv]
        exact hinc (i + 1) j hij' hj
      exact h.2.2.2.2 _ (hentry _ hi1).1 hleft hright (hentry _ hi1).2.1
    have heq : j = i + 1 := le_antisymm hji (add_one_le_iff.mpr hij)
    refine ⟨i, lt_of_lt_of_le hij (lt_add_one_iff.mp hj), ?_⟩
    rw [← heq, hiu, hjv, mPair_mUnpair hI0]
  · rintro ⟨i, hi, rfl⟩
    exact adjacent_of_enumeration hI0 s H g c hentry hinc hi

theorem exists_adjacent_enumeration (hI0 : ModelsISigma 0 M ∅)
    (s H g : M) (hcard : cardMask s H = g + 1) :
    ∃ c < exp2 (s * (g + 1)),
      (∀ i < g + 1, seqAt s c i < s ∧ bitM H (seqAt s c i) = 1 ∧
        cardMask (seqAt s c i) H = i) ∧
      (∀ i j : M, i < j → j < g + 1 → seqAt s c i < seqAt s c j) ∧
      ∀ p, Adj s H p ↔ ∃ i < g,
        mPair (seqAt s c i) (seqAt s c (i + 1)) = p := by
  obtain ⟨c, hc, hentry, hinc⟩ := exists_coded_enumeration hI0 s H (g + 1) hcard.ge
  exact ⟨c, hc, hentry, hinc, adjacent_iff_enumeration hI0 s H g c hcard hentry hinc⟩

end Pigeonhole_Principle.ComparisonAdjacent
