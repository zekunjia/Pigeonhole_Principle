module

public import Pigeonhole_Principle.ComparisonPresentationProperties
public import Pigeonhole_Principle.ConcentrationTransport

@[expose] public section

namespace Pigeonhole_Principle.PartitionSystem

open ExpArith ComparisonFormula

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

theorem comparisonPresentation_pair_mem_iff (P : PartitionSystem (n + 1) M)
    (hI0 : ModelsISigma 0 M ∅) (A : M) (hA : A < exp2 P.size)
    (hfull : ∀ x < P.size, bitM A x = 1) (q : M) :
    ((P.comparisonPresentation A hA).pairSystem hI0).Mem q ↔ P.system.Mem q := by
  rw [(P.comparisonPresentation A hA).pairSystem_mem hI0 q, P.domain_iff q]
  constructor
  · rintro ⟨x, _hx, y, hy, hxy, _hAx, _hAy, heq⟩
    exact ⟨x, y, hxy, hy, heq⟩
  · rintro ⟨x, y, hxy, hy, heq⟩
    exact ⟨x, lt_trans hxy hy, y, hy, hxy, hfull x (lt_trans hxy hy), hfull y hy, heq⟩

theorem comparisonPresentation_pair_to_original (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (A : M) (hA : A < exp2 P.size)
    (hI0 : ModelsISigma 0 M ∅) {q w B : M}
    (hw : ((P.comparisonPresentation A hA).pairSystem hI0).Rel q w) (hwB : w < B) :
    ∃ z < B, P.system.Rel q z := by
  obtain ⟨_hi, hmat⟩ := ((P.comparisonPresentation A hA).pairSystem_rel hI0 q w).mp hw
  have hrel := (ComparisonPresentation.formula_iff P.system.formula P.system.isPi M hI
    P.system.values P.size (mUnpair1 q) (mUnpair2 q) (mUnpair1 w) (mUnpair2 w)).mp hmat
  have hs := (ComparisonPresentation.rel_sound hI P.system.formula P.system.isPi
    P.system.values hrel).2
  obtain ⟨_hne, z, hz, hR⟩ := (P.system.not_cutoff_iff _ _ _).mp hs
  have hxy := hrel.2.1
  have hq : unorderedPair (mUnpair1 q) (mUnpair2 q) = q := by
    rw [unorderedPair_of_le hxy.le]
    exact mPair_mUnpair hI0 q
  refine ⟨z, lt_of_lt_of_le hz ?_, hq ▸ hR⟩
  exact le_trans (mUnpair1_le hI0 _) (le_trans (mUnpair2_le hI0 w) hwB.le)

theorem comparisonPresentation_pair_half_iff (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) (hfull : ∀ x < P.size, bitM A x = 1)
    (hI0 : ModelsISigma 0 M ∅) :
    ((P.comparisonPresentation A hA).pairSystem hI0).HalfConcentrated ↔
      P.system.HalfConcentrated := by
  let C := P.comparisonPresentation A hA
  constructor
  · intro hconc
    apply WitnessSystem.halfConcentrated_of_bounded_witness_reduction hI
      (C.pairSystem hI0) P.system id (.var 0)
      (fun q hq ↦ (P.comparisonPresentation_pair_mem_iff hI0 A hA hfull q).mpr hq) _ hconc
    intro B
    exact ⟨B, fun q _hq ⟨w, hw, hR⟩ ↦ P.comparisonPresentation_pair_to_original hI A hA hI0 hR hw⟩
  · intro hconc
    apply WitnessSystem.halfConcentrated_of_bounded_witness_reduction hI
      P.system (C.pairSystem hI0) id (.var 0)
      (fun q hq ↦ (P.comparisonPresentation_pair_mem_iff hI0 A hA hfull q).mp hq) _ hconc
    intro B
    obtain ⟨w, hw⟩ := P.comparisonPresentation_common_pair hI hT A hA B
    refine ⟨pairIndexBound (2 + w), fun q hq hqB ↦ ?_⟩
    obtain ⟨i, hi, hmat⟩ := hw q
      ((P.comparisonPresentation_pair_mem_iff hI0 A hA hfull q).mp hq) hqB
    refine ⟨mPair i w, mPair_lt_pairIndexBound hI0
      (le_trans hi.le le_self_add) le_add_self, (C.pairSystem_rel hI0 q _).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hi hmat

theorem comparisonPresentation_pair_concentrated_iff (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) (hfull : ∀ x < P.size, bitM A x = 1)
    (hI0 : ModelsISigma 0 M ∅) :
    ((P.comparisonPresentation A hA).pairSystem hI0).Concentrated ↔
      P.system.Concentrated := by
  constructor
  · intro h
    exact ((P.comparisonPresentation_pair_half_iff hI hT A hA hfull hI0).mp
      h.halfConcentrated).concentrated hI0
  · intro h
    exact ((P.comparisonPresentation_pair_half_iff hI hT A hA hfull hI0).mpr
      h.halfConcentrated).concentrated hI0

end Pigeonhole_Principle.PartitionSystem
