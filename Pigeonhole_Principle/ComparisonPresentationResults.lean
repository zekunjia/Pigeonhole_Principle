module

public import Pigeonhole_Principle.ComparisonPresentationCutoffs
public import Pigeonhole_Principle.ComparisonSystemConcentrationOpposite

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith ComparisonFormula

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

namespace PartitionSystem

theorem comparisonPresentation_restricted (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (A : M) (hA : A < exp2 P.size) (hfull : ∀ x < P.size, bitM A x = 1)
    (hI0 : ModelsISigma 0 M ∅) :
    (P.comparisonPresentation A hA).RestrictedStarHypotheses hI0 (2 * b + 1) := by
  have hT : P.Total := hconc.halfConcentrated.total hI0
  have hdiv : divM (2 * b + 1 + 1) 2 = b + 1 :=
    (divM_eq_and_modM_eq (q := b + 1) (r := 0) (by ring) ExpArith.two_pos).1
  refine ⟨P.comparisonPresentation_transitive hI hT A hA,
    (P.comparisonPresentation_pair_half_iff hI hT A hA hfull hI0).mpr hconc.halfConcentrated,
    P.comparisonPresentation_opposite_half hI hconc hb hwidth A hA hI0, ?_⟩
  intro B
  rw [hdiv]
  exact P.comparisonPresentation_unresolvedWidth hI hT A hA hfull hwidth B

end PartitionSystem

theorem comparison_presentation_cutoffs_and_concentration (hI : ModelsFirstOrderISigma (n + 1) M)
    (P : PartitionSystem (n + 1) M) (hT : P.Total)
    (A : M) (hA : A < exp2 P.size) (hfull : ∀ x < P.size, bitM A x = 1)
    (hI0 : ModelsISigma 0 M ∅) :
    let C := P.comparisonPresentation A hA
    C.Presents ∧
      (∀ x y i : M, C.Rel x y i ↔ RawColor P.system.formula P.system.values P.size x y i) ∧
      (∀ B : M, ∃ w : M, ∀ x y i : M, C.Rel x y i → ¬ P.Cutoff B x y →
        FOHolds C.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc C.values x) y) i) w)) ∧
      (∀ W : M, ∃ B : M, ∀ x < P.size, ∀ y < P.size,
        C.UnresolvedEq W x y ↔ P.Cutoff B x y) ∧
      ((C.pairSystem hI0).Concentrated ↔ P.system.Concentrated) :=
  ⟨P.comparisonPresentation_presents hI hT A hA,
    P.comparisonPresentation_rel_iff hI A hA,
    P.comparisonPresentation_common hI A hA,
    P.comparisonPresentation_cutoff hI hT A hA,
    P.comparisonPresentation_pair_concentrated_iff hI hT A hA hfull hI0⟩

theorem comparison_presentation_concentrated_star_systems (hI : ModelsFirstOrderISigma (n + 1) M)
    (P : PartitionSystem (n + 1) M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (A : M) (hA : A < exp2 P.size) (hfull : ∀ x < P.size, bitM A x = 1)
    (hI0 : ModelsISigma 0 M ∅) :
    let C := P.comparisonPresentation A hA
    C.Presents ∧ C.NoHomogeneous (2 * b + 1) ∧
      C.RestrictedStarHypotheses hI0 (2 * b + 1) ∧
      (C.pairSystem hI0).Concentrated ∧
      (C.oppositeSystem hI0 (2 * b + 1)).Concentrated := by
  have hT : P.Total := hconc.halfConcentrated.total hI0
  exact ⟨P.comparisonPresentation_presents hI hT A hA,
    P.comparisonPresentation_noHomogeneous hI hconc hb hwidth A hA,
    P.comparisonPresentation_restricted hI hconc hb hwidth A hA hfull hI0,
    (P.comparisonPresentation_pair_concentrated_iff hI hT A hA hfull hI0).mpr hconc,
    P.comparisonPresentation_opposite_concentrated hI hconc hb hwidth A hA hI0⟩

end Pigeonhole_Principle
