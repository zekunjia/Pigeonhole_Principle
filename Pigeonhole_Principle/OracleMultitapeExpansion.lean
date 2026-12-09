module

public import Pigeonhole_Principle.OneRandomExpansion
public import Pigeonhole_Principle.OracleMultitapeRandomnessEquivalence

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open BinaryString

universe u

variable {M : Type u} [ExpArith M] {R : Set M}

/-- A model of IΣ₁ admitting an amenable 2-random set has a second-order expansion on the same
number domain satisfying RCA₀ and relative 2-randomness. -/
theorem exists_randomness_expansion_of_amenable_random (hI : ModelsFirstOrderISigma 1 M) (hR : Amenable R)
    (hr : SourceRandom R ∅) :
    ∃ S : Set (Set M), ModelsRCA0 M S ∧ ModelsRAN M S := by
  have hc := (sourceRandom_iff_certificate (oracleISigma_empty_of_firstOrder hI) hR).mp hr
  obtain ⟨S, hS, hRan⟩ := Randomness.exists_randomness_expansion_of_amenable_random hI hR hc
  exact ⟨S, hS, (modelsRAN_iff_arithmetic hS).mpr hRan⟩

/-- A countable model of IΣ₁ with an amenable 2-random set has a countable second-order
expansion satisfying RCA₀ and relative 2-randomness. -/
theorem exists_countable_randomness_expansion_of_amenable_random [Countable M]
    (hI : ModelsFirstOrderISigma 1 M) (hR : Amenable R) (hr : SourceRandom R ∅) :
    ∃ S : Set (Set M), S.Countable ∧ ModelsRCA0 M S ∧ ModelsRAN M S := by
  have hc := (sourceRandom_iff_certificate (oracleISigma_empty_of_firstOrder hI) hR).mp hr
  obtain ⟨S, hSc, hS, hRan⟩ := Randomness.exists_countable_randomness_expansion_of_amenable_random hI hR hc
  exact ⟨S, hSc, hS, (modelsRAN_iff_arithmetic hS).mpr hRan⟩

theorem column_tower_models_randomness
    (hI : ModelsFirstOrderISigma 1 M) (hR : Amenable R) (hr : SourceRandom R ∅) :
    ModelsRCA0 M (Randomness.ColumnTower.secondOrder R) ∧
      ModelsRAN M (Randomness.ColumnTower.secondOrder R) := by
  have hc := (sourceRandom_iff_certificate (oracleISigma_empty_of_firstOrder hI) hR).mp hr
  obtain ⟨hS, hRan⟩ := Randomness.column_tower_models_randomness hI hR hc
  exact ⟨hS, (modelsRAN_iff_arithmetic hS).mpr hRan⟩

end Pigeonhole_Principle.OracleMultitape
