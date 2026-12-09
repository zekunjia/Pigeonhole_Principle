module

public import Pigeonhole_Principle.AmenableRandomInduction
public import Pigeonhole_Principle.RandomExpansionColumns
public import Pigeonhole_Principle.OracleEmptyInterpretation

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open BinaryString

variable {M : Type*} [ExpArith M] {R : Set M}

theorem Rand.empty_oracleInduction (hr : Rand R ∅)
    (hI : ModelsFirstOrderISigma 1 M) (hR : Amenable R) :
    ModelsOracleISigma 1 M R :=
  OracleDeltaOneIdeal.oracleInduction
    (hr.oracleInduction (oracleISigma_empty_of_firstOrder hI) hR)
    (OracleDeltaOneSet.right_join ∅ R)

/-- A model of IΣ₁ admitting an amenable 2-random set has a second-order expansion on the same
number domain satisfying RCA₀ and relative 2-randomness. -/
theorem exists_randomness_expansion_of_amenable_random (hI : ModelsFirstOrderISigma 1 M) (hR : Amenable R)
    (hr : Rand R ∅) :
    ∃ S : Set (Set M), ModelsRCA0 M S ∧ ModelsRAN M S :=
  ColumnTower.exists_expansion_of_oracle_induction (hr.empty_oracleInduction hI hR) hr

theorem exists_countable_randomness_expansion_of_amenable_random [Countable M]
    (hI : ModelsFirstOrderISigma 1 M) (hR : Amenable R) (hr : Rand R ∅) :
    ∃ S : Set (Set M), S.Countable ∧ ModelsRCA0 M S ∧ ModelsRAN M S :=
  ColumnTower.exists_countable_expansion_of_oracle_induction
    (hr.empty_oracleInduction hI hR) hr

theorem column_tower_models_randomness
    (hI : ModelsFirstOrderISigma 1 M) (hR : Amenable R) (hr : Rand R ∅) :
    ModelsRCA0 M (ColumnTower.secondOrder R) ∧ ModelsRAN M (ColumnTower.secondOrder R) :=
  ⟨ColumnTower.modelsRCA0 (hr.empty_oracleInduction hI hR),
    ColumnTower.modelsRAN (hr.empty_oracleInduction hI hR) hr⟩

end Pigeonhole_Principle.Randomness
