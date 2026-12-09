module

public import Pigeonhole_Principle.PathSystems
public import Pigeonhole_Principle.PartitionCutoffCoding
public import Pigeonhole_Principle.DefinableCardinality
public import Pigeonhole_Principle.WitnessStages
public import Pigeonhole_Principle.ComparisonSequenceCoding

@[expose] public section

namespace Pigeonhole_Principle.PathSystem

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem representative_pred_verified (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g B a : M)
    (_ha : a < g + 1) (hpos : 0 < a)
    (hrep : ClassRepresentative ((system S hI0 g).Cutoff B) a) :
    Verified S B (subM a 1) := by
  have ha1 : 1 ≤ a := by simpa only [zero_add] using (add_one_le_iff.mpr hpos)
  have hpred : subM a 1 + 1 = a := subM_add_cancel ha1
  have hlt : subM a 1 < a := lt_of_lt_of_eq (ExpArith.lt_add_one (subM a 1)) hpred
  obtain ⟨_, z, hz, hr⟩ := ((system S hI0 g).not_cutoff_iff B (subM a 1) a).mp
    (hrep _ hlt)
  rw [unorderedPair_of_le hlt.le] at hr
  have hraw := (system_rel_iff S hI0 g _ z).mp hr
  simp only [RawRel, mUnpair1_mPair hI0, mUnpair2_mPair hI0] at hraw
  have heq : mUnpair1 z = subM a 1 := le_antisymm
    (lt_add_one_iff.mp (by simpa only [hpred] using hraw.2.2.2.1)) hraw.2.2.1
  exact ⟨mUnpair2 z, by simpa only [← heq, mPair_mUnpair hI0] using hz,
    by simpa only [heq] using hraw.2.2.2.2⟩

theorem width_atMost (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (g b : M) (hg : 0 < g) (hdom : ∀ x, S.Mem x ↔ x < g)
    (hstage : ∀ B D : M, S.IsStage B D → cardMask S.bound D ≤ b) :
    (partition S hI0 g hg).WidthAtMost (b + 1) := by
  let P := partition S hI0 g hg
  intro B
  obtain ⟨A, hA⟩ := P.exists_cutoff_class_representatives hI B
  have hzero : 0 < g + 1 := lt_of_le_of_lt zero_le (ExpArith.lt_add_one g)
  have hA0 : bitM A 0 = 1 := (hA.2 0 hzero).mpr
    (fun y hy ↦ (not_lt_of_ge zero_le hy).elim)
  obtain ⟨A', hA', hcard, hbits⟩ := exists_delete_bit hI0 (g + 1) A 0 hA.1 hzero hA0
  obtain ⟨D, hD⟩ := S.stage_exists hI B
  have hpredmem : ∀ a < g + 1, bitM A' a = 1 → S.Mem (subM a 1) := by
    intro a ha hbit
    have hpos : 0 < a := lt_of_le_of_ne zero_le ((hbits a ha).mp hbit).2.symm
    have ha1 : 1 ≤ a := by simpa only [zero_add] using (add_one_le_iff.mpr hpos)
    have hpred : subM a 1 + 1 = a := subM_add_cancel ha1
    have hlt : subM a 1 < a := lt_of_lt_of_eq (ExpArith.lt_add_one (subM a 1)) hpred
    exact (hdom _).mpr (lt_of_lt_of_le hlt (lt_add_one_iff.mp ha))
  have hle : cardMask (g + 1) A' ≤ cardMask S.bound D := by
    apply cardMask_le_of_definable_injection hI0 (g + 1) A' S.bound D
      (fun a ↦ subM a 1) ((Delta0Function.var 0).subM (.const 1))
    · exact fun a ha hbit ↦ (hpredmem a ha hbit).1
    · intro a ha hbit
      have hmem := hpredmem a ha hbit
      have hpos : 0 < a := lt_of_le_of_ne zero_le ((hbits a ha).mp hbit).2.symm
      obtain ⟨w, hw, hr⟩ := representative_pred_verified S hI0 g B a ha hpos
        ((hA.2 a ha).mp ((hbits a ha).mp hbit).1)
      exact (hD.2 _ hmem.1).mpr ⟨hmem.2, w,
        lt_of_le_of_lt (le_mPair_right hI0 _ _) hw, hr⟩
    · intro a ha hbit c hc hcbit heq
      have hapos : 0 < a := lt_of_le_of_ne zero_le ((hbits a ha).mp hbit).2.symm
      have hcpos : 0 < c := lt_of_le_of_ne zero_le ((hbits c hc).mp hcbit).2.symm
      have ha1 : 1 ≤ a := by simpa only [zero_add] using (add_one_le_iff.mpr hapos)
      have hc1 : 1 ≤ c := by simpa only [zero_add] using (add_one_le_iff.mpr hcpos)
      calc
        a = subM a 1 + 1 := (subM_add_cancel ha1).symm
        _ = subM c 1 + 1 := congrArg (fun x ↦ x + 1) heq
        _ = c := subM_add_cancel hc1
  refine ⟨A, hA, ?_⟩
  change cardMask (g + 1) A ≤ b + 1
  rw [← hcard]
  exact add_le_add_left (hle.trans (hstage B D hD)) 1

end Pigeonhole_Principle.PathSystem
