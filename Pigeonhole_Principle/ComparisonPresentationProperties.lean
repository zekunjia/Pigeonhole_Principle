module

public import Pigeonhole_Principle.ComparisonPresentationDefinitions
public import Pigeonhole_Principle.PartitionConcentrationBound

@[expose] public section

namespace Pigeonhole_Principle.PartitionSystem

open ExpArith ComparisonFormula

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

noncomputable def comparisonPresentation (P : PartitionSystem (n + 1) M)
    (A : M) (hA : A < exp2 P.size) : PresentedColoring (n + 1) M :=
  ComparisonPresentation.coloring P.system.formula P.system.isPi P.system.values P.size A hA

theorem comparisonPresentation_rel_iff (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (A : M) (hA : A < exp2 P.size)
    (x y i : M) :
    (P.comparisonPresentation A hA).Rel x y i ↔
      RawColor P.system.formula P.system.values P.size x y i :=
  ComparisonPresentation.coloring_rel_iff hI P.system.formula P.system.isPi
    P.system.values P.size A hA x y i

theorem comparisonPresentation_presents (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) : (P.comparisonPresentation A hA).Presents := by
  intro x _hx y hy hxy _hAx _hAy
  simpa only [P.comparisonPresentation_rel_iff hI A hA] using
    P.rawColor_total_unique hI hT hxy hy

theorem comparisonPresentation_transitive (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) : (P.comparisonPresentation A hA).Transitive := by
  intro x _hx y _hy z hz _hAx _hAy _hAz hxy hyz i _hi hxyC hyzC
  exact (P.comparisonPresentation_rel_iff hI A hA x z i).mpr
    (P.rawColor_trans hI hT hxy hyz hz
      ((P.comparisonPresentation_rel_iff hI A hA x y i).mp hxyC)
      ((P.comparisonPresentation_rel_iff hI A hA y z i).mp hyzC))

theorem comparisonPresentation_noHomogeneous (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (A : M) (hA : A < exp2 P.size) :
    (P.comparisonPresentation A hA).NoHomogeneous (2 * b + 1) := by
  rintro ⟨t, i, hi, ht, hbound, hinc, hhom⟩
  apply P.no_homogeneous_two_mul_add_one hI hconc hb hwidth P.size t i hi
  exact ⟨ht, fun j hj ↦ (hbound j hj).1, hinc,
    fun j l hjl hl ↦ (P.comparisonPresentation_rel_iff hI A hA _ _ i).mp (hhom j l hjl hl)⟩

theorem comparisonPresentation_common (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (A : M) (hA : A < exp2 P.size) (B : M) :
    ∃ w : M, ∀ x y i : M,
      (P.comparisonPresentation A hA).Rel x y i → ¬ P.Cutoff B x y →
        FOHolds (P.comparisonPresentation A hA).formula
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (P.comparisonPresentation A hA).values x) y) i) w) := by
  obtain ⟨w, _hB, _hW, hw⟩ := ComparisonPresentation.exists_common hI
    P.system.formula P.system.isPi P.system.values P.size B
  refine ⟨w, fun x y i hc hsep ↦ ?_⟩
  apply (ComparisonPresentation.formula_iff P.system.formula P.system.isPi M hI
    P.system.values P.size x y i w).mpr
  exact hw x y i ((P.comparisonPresentation_rel_iff hI A hA x y i).mp hc) hsep

theorem comparisonPresentation_common_pair (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) (B : M) :
    ∃ w : M, ∀ q, P.system.Mem q → (∃ z < B, P.system.Rel q z) →
      ∃ i < 2, FOHolds (P.comparisonPresentation A hA).formula
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (P.comparisonPresentation A hA).values (mUnpair1 q)) (mUnpair2 q)) i) w) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨w, hw⟩ := P.comparisonPresentation_common hI A hA B
  refine ⟨w, fun q hq hqB ↦ ?_⟩
  obtain ⟨x, y, hxy, hy, rfl⟩ := (P.domain_iff q).mp hq
  obtain ⟨i, hi, _huniq⟩ := P.rawColor_total_unique hI hT hxy hy
  refine ⟨i, hi.1, ?_⟩
  simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  apply hw x y i ((P.comparisonPresentation_rel_iff hI A hA x y i).mpr hi.2)
  apply (P.system.not_cutoff_iff B x y).mpr
  exact ⟨hxy.ne, by simpa only [unorderedPair_of_le hxy.le] using hqB⟩

theorem comparisonPresentation_star_resolved (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) {x B : M} (hx : x < P.size)
    (hstar : ∀ y < P.size, y ≠ x → ∃ z < B, P.system.Rel (unorderedPair x y) z) :
    ∃ w : M, ∀ y < P.size, y ≠ x →
      ∃ i < 2, (P.comparisonPresentation A hA).Witness x y i w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨w, hw⟩ := P.comparisonPresentation_common_pair hI hT A hA B
  refine ⟨w, fun y hy hne ↦ ?_⟩
  obtain ⟨i, hi, hwit⟩ := hw (unorderedPair x y) (P.unorderedPair_mem hx hy hne.symm)
    (hstar y hy hne)
  refine ⟨i, hi, ?_⟩
  simpa only [PresentedColoring.Witness, unorderedPair, mUnpair1_mPair hI0,
    mUnpair2_mPair hI0] using hwit

end Pigeonhole_Principle.PartitionSystem
