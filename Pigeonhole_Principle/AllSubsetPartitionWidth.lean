module

public import Pigeonhole_Principle.AllSubsetPartitionSystems
public import Pigeonhole_Principle.SourcePartitionProfiles
public import Pigeonhole_Principle.PartitionCutoffCoding
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle.AllSubsetPartition

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem exists_verifiedMask (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (s b B : M)
    (hbound : S.bound = exp2 s) (hdom : ∀ j, S.Mem j ↔ j < exp2 s)
    (hstage : ∀ W D, S.IsStage W D → cardMask S.bound D ≤ b) :
    ∃ J < exp2 (exp2 s),
      (∀ j < exp2 s, bitM J j = 1 ↔ Verified S s B j) ∧
      cardMask (exp2 s) J ≤ b := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hP : PiDefinable n (fun v : Fin 1 → M ↦
      ∃ w < B, S.Rel (v 0) w ∧ mPair (v 0) w < B) :=
    ((S.pi_relation.and_delta0
      ((Delta0Function.pair hI0 (.var 0) (.var 1)).lt (.const B))).bounded_ex
        hI (.const B)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨J, hJ, hJs⟩ := hP.exists_bitmask hI (exp2 s)
  have hbits (j : M) (hj : j < exp2 s) : bitM J j = 1 ↔ Verified S s B j := by
    rw [hJs j hj]
    constructor
    · rintro ⟨w, _hw, hr, hp⟩
      exact ⟨hj, w, hp, hr⟩
    · rintro ⟨_, w, hp, hr⟩
      exact ⟨w, lt_of_le_of_lt (le_mPair_right hI0 _ _) hp, hr, hp⟩
  obtain ⟨D, hD⟩ := S.stage_exists hI B
  have hsub : cardMask (exp2 s) J ≤ cardMask (exp2 s) D := by
    apply cardMask_le_of_bits_le hI0
    intro j hj
    rcases bitM_eq_zero_or_one hI0 J j with hz | ho
    · rw [hz]
      exact zero_le
    · obtain ⟨_, w, hp, hr⟩ := (hbits j hj).mp ho
      have hmem := (hdom j).mpr hj
      have hDj : bitM D j = 1 := (hD.2 j hmem.1).mpr
        ⟨hmem.2, w, lt_of_le_of_lt (le_mPair_right hI0 _ _) hp, hr⟩
      rw [ho, hDj]
  exact ⟨J, hJ, hbits, hsub.trans (by simpa only [hbound] using hstage B D hD)⟩

theorem width_atMost (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (s b : M) (hs : 2 ≤ s)
    (hbound : S.bound = exp2 s) (hdom : ∀ j, S.Mem j ↔ j < exp2 s)
    (hstage : ∀ W D, S.IsStage W D → cardMask S.bound D ≤ b) :
    (partition S hI0 s hs).WidthAtMost (exp2 b) := by
  intro B
  obtain ⟨J, _hJ, hJs, hcardJ⟩ := exists_verifiedMask S hI s b B hbound hdom hstage
  obtain ⟨A, hA⟩ := (partition S hI0 s hs).exists_cutoff_class_representatives hI B
  refine ⟨A, hA, ?_⟩
  apply le_trans (SourcePartition.class_representatives_card_le_profiles hI0
    s (exp2 s) J hA ?_) (exp2_mono hcardJ)
  intro x hx y hy
  change (system S hI0 s).Cutoff B x y ↔ _
  rw [cutoff_iff S hI0 s B hx hy]
  constructor
  · exact fun h j hj hJj ↦ h j ((hJs j hj).mp hJj)
  · exact fun h j hj ↦ h j hj.1 ((hJs j hj.1).mpr hj)

end Pigeonhole_Principle.AllSubsetPartition
