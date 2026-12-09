module

public import Pigeonhole_Principle.StarBlockImplications
public import Pigeonhole_Principle.GeneralizedPigeonhole
public import Pigeonhole_Principle.PHPDefinitions
public import Pigeonhole_Principle.UniformAllSubsetPartition
public import Pigeonhole_Principle.ComparisonPresentationProperties

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem exists_natural_orientation (hI0 : ModelsISigma 0 M ∅) (B R : M) :
    ∃ O : M, IsOrientation B R O := by
  have hp : Delta0Definable (fun w : Fin 1 → M ↦ mUnpair1 (w 0) < mUnpair2 (w 0)) :=
    (Delta0Function.unpairLeft hI0 (.var 0)).lt (.unpairRight hI0 (.var 0))
  obtain ⟨O, hO, hbits⟩ := hp.exists_bitmask hI0 (pairIndexBound B)
  refine ⟨O, hO, fun x hx y hy _hRx _hRy hne ↦ ?_⟩
  have hxy := hbits (mPair x y) (mPair_lt_pairIndexBound hI0 hx.le hy.le)
  have hyx := hbits (mPair y x) (mPair_lt_pairIndexBound hI0 hy.le hx.le)
  have hxy' : bitM O (mPair x y) = 1 ↔ x < y := by
    simpa only [Matrix.cons_val_zero, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hxy
  have hyx' : bitM O (mPair y x) = 1 ↔ y < x := by
    simpa only [Matrix.cons_val_zero, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hyx
  rw [hxy']
  change x < y ↔ ¬ bitM O (mPair y x) = 1
  rw [hyx']
  exact ⟨fun h ↦ not_lt_of_ge h.le, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne⟩

theorem exists_uniform_injections_of_not_gphp (hnot : ¬ ModelsGPHP n M) :
    ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma n ∧
      ∃ m : M, 0 < m ∧ ∀ s : M, ∃ v : Fin p → M, FormulaInjection θ v s m := by
  classical
  unfold ModelsGPHP at hnot
  push Not at hnot
  obtain ⟨p, θ, hθ, m, hm⟩ := hnot
  obtain ⟨v, hv⟩ := hm 1
  exact ⟨p, θ, hθ, m, hv.target_pos_of_source_pos zero_lt_one, hm⟩

theorem exists_positive_exp_predecessor
    {m : M} (hm : 0 < m) : ∃ b : M, 1 ≤ b ∧ exp2 m = b + 1 := by
  have hm1 : (1 : M) ≤ m := by simpa only [zero_add] using add_one_le_iff.mpr hm
  have he2 : (2 : M) ≤ exp2 m := by simpa only [exp2_one] using exp2_mono hm1
  obtain ⟨b, hb⟩ := exists_add_of_le (le_trans one_le_two he2)
  have he : exp2 m = b + 1 := by simpa only [add_comm] using hb
  refine ⟨b, ?_, he⟩
  have htwo : (1 : M) + 1 ≤ b + 1 := by simpa only [one_add_one_eq_two, ← he] using he2
  exact (add_le_add_iff_right 1).mp htwo

namespace PartitionSystem

theorem comparisonPresentation_noPersistentStar
    (P : PartitionSystem (n + 1) M) (hI : ModelsFirstOrderISigma (n + 1) M)
    (hT : P.Total) (A : M) (hA : A < exp2 P.size)
    (hstars : ∀ x < P.size, ∃ B : M, ∀ y < P.size, y ≠ x →
      ∃ z < B, P.system.Rel (unorderedPair x y) z) :
    ∀ R O x : M, x < P.size → ¬ (P.comparisonPresentation A hA).PersistentOutgoingStar R O x := by
  intro R O x hx
  obtain ⟨B, hB⟩ := hstars x hx
  obtain ⟨w, hw⟩ := P.comparisonPresentation_star_resolved hI hT A hA hx hB
  apply (P.comparisonPresentation A hA).not_persistent_of_resolved_star
  refine ⟨w + 1, fun y hy hne ↦ ?_⟩
  obtain ⟨i, hi, hwi⟩ := hw y hy hne
  exact ⟨i, hi, w, ExpArith.lt_add_one w, hwi⟩

end PartitionSystem

end Pigeonhole_Principle
