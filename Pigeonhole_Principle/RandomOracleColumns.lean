module

public import Pigeonhole_Principle.SecondOrderAscendingUnion
public import Pigeonhole_Principle.RandomnessOracleWeakening

@[expose] public section

namespace Pigeonhole_Principle.Randomness.ColumnTower

variable {M : Type*} [ExpArith M]

def tail (R : Set M) : ℕ → Set M
  | 0 => R
  | n + 1 => OracleOdd (tail R n)

def column (R : Set M) (n : ℕ) : Set M := OracleEven (tail R n)

noncomputable def oracle (R : Set M) : ℕ → Set M
  | 0 => ∅
  | n + 1 => OracleSetJoin (oracle R n) (column R n)

noncomputable def ideal (R : Set M) (n : ℕ) : Set (Set M) :=
  OracleDeltaOneIdeal (oracle R n)

noncomputable def secondOrder (R : Set M) : Set (Set M) :=
  SecondOrderUnion (ideal R)

theorem tail_deltaOne (R : Set M) (n : ℕ) : OracleDeltaOneSet R (tail R n) := by
  induction n with
  | zero => exact OracleDeltaOneSet.self R
  | succ n ih => exact ih.odd

theorem column_deltaOne (R : Set M) (n : ℕ) : OracleDeltaOneSet R (column R n) :=
  (tail_deltaOne R n).even

theorem oracle_deltaOne {R : Set M} (hI : ModelsOracleISigma 1 M R) (n : ℕ) :
    OracleDeltaOneSet R (oracle R n) := by
  induction n with
  | zero => exact OracleDeltaOneSet.empty R
  | succ n ih => exact OracleDeltaOneSet.join hI ih (column_deltaOne R n)

theorem oracle_induction {R : Set M} (hI : ModelsOracleISigma 1 M R) (n : ℕ) :
    ModelsOracleISigma 1 M (oracle R n) :=
  OracleDeltaOneIdeal.oracleInduction hI (oracle_deltaOne hI n)

theorem ideal_modelsRCA0 {R : Set M} (hI : ModelsOracleISigma 1 M R) (n : ℕ) :
    ModelsRCA0 M (ideal R n) := OracleDeltaOneIdeal.modelsRCA0 (oracle_induction hI n)

theorem ideal_step {R : Set M} (hI : ModelsOracleISigma 1 M R) (n : ℕ) :
    ideal R n ⊆ ideal R (n + 1) :=
  OracleDeltaOneIdeal.mono (oracle_induction hI (n + 1))
    (OracleDeltaOneSet.left_join (oracle R n) (column R n))

theorem ideal_monotone {R : Set M} (hI : ModelsOracleISigma 1 M R) :
    Monotone (ideal R) := monotone_nat_of_le_succ (ideal_step hI)

theorem column_mem_next (R : Set M) (n : ℕ) : column R n ∈ ideal R (n + 1) :=
  OracleDeltaOneSet.right_join (oracle R n) (column R n)

theorem column_mem_secondOrder (R : Set M) (n : ℕ) : column R n ∈ secondOrder R :=
  ⟨n + 1, column_mem_next R n⟩

theorem modelsRCA0 {R : Set M} (hI : ModelsOracleISigma 1 M R) :
    ModelsRCA0 M (secondOrder R) :=
  modelsRCA0_secondOrderUnion (ideal_monotone hI) (ideal_modelsRCA0 hI)

theorem countable [Countable M] (R : Set M) : (secondOrder R).Countable :=
  secondOrderUnion_countable (fun n ↦ OracleDeltaOneIdeal.countable (oracle R n))

theorem tail_eq_join (hI0 : ModelsISigma 0 M ∅) (R : Set M) (n : ℕ) :
    tail R n = OracleSetJoin (column R n) (tail R (n + 1)) :=
  (oracleSetJoin_columns hI0 (tail R n)).symm

end Pigeonhole_Principle.Randomness.ColumnTower
