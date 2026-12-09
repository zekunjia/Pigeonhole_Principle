module

public import Pigeonhole_Principle.RandomOracleColumns
public import Pigeonhole_Principle.RandomnessRelativeSplitting
public import Pigeonhole_Principle.ParityColumnRandomness
public import Pigeonhole_Principle.RandomnessSchemes

@[expose] public section

namespace Pigeonhole_Principle.Randomness.ColumnTower

open BinaryString

variable {M : Type*} [ExpArith M] {R : Set M}

theorem tail_amenable (hI : ModelsOracleISigma 1 M R) (n : ℕ) :
    Amenable (tail R n) :=
  amenable_of_rca0 (OracleDeltaOneIdeal.modelsRCA0 hI) (tail_deltaOne R n)

theorem tail_random (hI : ModelsOracleISigma 1 M R) (hr : Rand R ∅) (n : ℕ) :
    Rand (tail R n) (oracle R n) := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    have hj := tail_eq_join hI0 R n
    have hjoin : Rand (OracleSetJoin (column R n) (tail R (n + 1))) (oracle R n) :=
      hj ▸ ih
    exact hjoin.split_relative (oracle_induction hI n) (oracle_induction hI (n + 1))
      (hj ▸ tail_amenable hI n)

theorem column_random (hI : ModelsOracleISigma 1 M R) (hr : Rand R ∅) (n : ℕ) :
    Rand (column R n) (oracle R n) :=
  (tail_random hI hr n).even (oracle_induction hI n) (tail_amenable hI n)

theorem modelsRAN (hI : ModelsOracleISigma 1 M R) (hr : Rand R ∅) :
    ModelsRAN M (secondOrder R) := by
  intro A hA
  obtain ⟨n, hn⟩ := hA
  refine ⟨column R n, column_mem_secondOrder R n, ?_⟩
  exact ((column_random hI hr n).of_deltaOne (oracle_induction hI n) hn).sourceRandom
    (OracleDeltaOneIdeal.oracleInduction (oracle_induction hI n) hn)

theorem exists_expansion_of_oracle_induction
    (hI : ModelsOracleISigma 1 M R) (hr : Rand R ∅) :
    ∃ S : Set (Set M), ModelsRCA0 M S ∧ ModelsRAN M S :=
  ⟨secondOrder R, modelsRCA0 hI, modelsRAN hI hr⟩

theorem exists_countable_expansion_of_oracle_induction [Countable M]
    (hI : ModelsOracleISigma 1 M R) (hr : Rand R ∅) :
    ∃ S : Set (Set M), S.Countable ∧ ModelsRCA0 M S ∧ ModelsRAN M S :=
  ⟨secondOrder R, countable R, modelsRCA0 hI, modelsRAN hI hr⟩

end Pigeonhole_Principle.Randomness.ColumnTower
