module

public import Pigeonhole_Principle.CutPropagationResults
public import Pigeonhole_Principle.PreservationNecessity
public import Pigeonhole_Principle.ConcentrationObstructions

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

theorem exists_persistent_failing_weight_of_not_half
    (hM : ModelsFirstOrderISigma (n + 1) M) (S : WitnessSystem (n + 1) M)
    (hnot : ¬ S.HalfConcentrated) :
    ∃ K c L d : M, S.RowHalfFailureAt K c L d ∧
      ∀ (N : Type u) [ExpArith N] (_hN : ModelsFirstOrderISigma (n + 1) N)
        (e : M → N) (he : IsSigmaElementary (n + 2) e),
        (S.map he).RowHalfFailureAt (e K) (e c) (e L) (e d) := by
  apply exists_persistent_failing_weight hM S
  intro hrow
  exact hnot (hrow.halfConcentrated ((modelsFirstOrderISigma_iff 0 M).mp hM.zero))

theorem exists_weight_obstructing_totality_in_extensions
    (hM : ModelsFirstOrderISigma (n + 1) M) (S : WitnessSystem (n + 1) M)
    (hTotal : S.Total) (hnot : ¬ S.HalfConcentrated) :
    ∃ K c L d : M, S.RowHalfFailureAt K c L d ∧
      ∀ (N : Type u) [ExpArith N] (_hN : ModelsFirstOrderISigma (n + 1) N)
        (e : M → N) (he : IsSigmaElementary (n + 2) e),
        (S.map he).RowHalfFailureAt (e K) (e c) (e L) (e d) ∧
        (ModelsWPHP (n + 2) N →
          ∃ x : N, (S.map he).Mem x ∧ (∀ z : N, ¬ (S.map he).Rel x z) ∧
            x ∉ Set.range e) := by
  obtain ⟨K, c, L, d, hfailure, htargets⟩ :=
    exists_persistent_failing_weight_of_not_half hM S hnot
  refine ⟨K, c, L, d, hfailure, fun N _ hN e he ↦ ?_⟩
  exact ⟨htargets N hN e he,
    fun hW ↦ exists_new_element_without_witness_of_not_half_concentrated hM hN he hW S hTotal hnot⟩

end Pigeonhole_Principle
