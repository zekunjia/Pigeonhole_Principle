module

public import Pigeonhole_Principle.OracleCounterBranches
public import Pigeonhole_Principle.OracleCounterRegisterMacros
public import Pigeonhole_Principle.OracleCounterBooleanInvariants

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith
open OracleProgram (truthValue)

variable {r : ℕ}

@[reducible] def setOne (i : Fin r) : Routine r := (clear i).seq (inc i)

@[reducible] def oracleBit (i : Fin r) : Routine r := branchQuery i (setOne i) (clear i)

@[reducible] def impliesBit (i j : Fin r) : Routine r :=
  branchZero i (setOne i) (branchZero j (clear i) (setOne i))

@[reducible] def andFlag (flag result : Fin r) : Routine r :=
  branchZero result (clear flag) skip

@[reducible] def orFlag (flag result : Fin r) : Routine r :=
  branchZero result skip (setOne flag)

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem Runs.setOne (hI : ModelsOracleISigma 1 M Z) (i : Fin r) (v : Fin r → M) :
    Runs Z (Routine.setOne i) v (Function.update v i 1) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have h := (Runs.clear hI i v).seq hI (runs_inc hI0 Z i (Function.update v i 0))
  simpa only [Routine.setOne, Function.update_self, Function.update_idem, zero_add] using h

theorem Runs.oracleBit (hI : ModelsOracleISigma 1 M Z) (i : Fin r) (v : Fin r → M) :
    Runs Z (Routine.oracleBit i) v (Function.update v i (truthValue (v i ∈ Z))) := by
  classical
  by_cases hi : v i ∈ Z
  · simpa only [Routine.oracleBit, truthValue, hi, ite_true] using
      (Runs.setOne hI i v).branchQuery_yes (B := Routine.clear i) hI i hi
  · simpa only [Routine.oracleBit, truthValue, hi, ite_false] using
      (Runs.clear hI i v).branchQuery_no (A := Routine.setOne i) hI i hi

theorem Runs.impliesBit (hI : ModelsOracleISigma 1 M Z) (i j : Fin r) (v : Fin r → M) :
    Runs Z (Routine.impliesBit i j) v (Function.update v i (truthValue (v i = 0 ∨ v j ≠ 0))) := by
  classical
  by_cases hi : v i = 0
  · simpa [Routine.impliesBit, truthValue, hi] using
      (Runs.setOne hI i v).branchZero_zero (B := Routine.branchZero j (Routine.clear i) (Routine.setOne i)) hI i hi
  · by_cases hj : v j = 0
    · have h := (Runs.clear hI i v).branchZero_zero (B := Routine.setOne i) hI j hj
      simpa [Routine.impliesBit, truthValue, hi, hj] using
        h.branchZero_nonzero (A := Routine.setOne i) hI i hi
    · have h := (Runs.setOne hI i v).branchZero_nonzero (A := Routine.clear i) hI j hj
      simpa [Routine.impliesBit, truthValue, hi, hj] using
        h.branchZero_nonzero (A := Routine.setOne i) hI i hi

theorem Runs.andFlag (hI : ModelsOracleISigma 1 M Z) (flag result : Fin r)
    (v : Fin r → M) (P Q : Prop) (hP : v flag = truthValue P) (hQ : v result = truthValue Q) :
    Runs Z (Routine.andFlag flag result) v (Function.update v flag (truthValue (P ∧ Q))) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  by_cases hq : Q
  · have hr : v result ≠ 0 := by rw [hQ]; simp [truthValue, hq]
    have h := (runs_skip hI0 Z v).branchZero_nonzero (A := Routine.clear flag) hI result hr
    have he : Function.update v flag (truthValue (P ∧ Q)) = v := by
      simp only [hq, and_true]
      rw [← hP, Function.update_eq_self]
    simpa only [Routine.andFlag, he] using h
  · have hr : v result = 0 := by simpa [truthValue, hq] using hQ
    simpa [Routine.andFlag, truthValue, hq] using
      (Runs.clear hI flag v).branchZero_zero (B := Routine.skip) hI result hr

theorem Runs.orFlag (hI : ModelsOracleISigma 1 M Z) (flag result : Fin r)
    (v : Fin r → M) (P Q : Prop) (hP : v flag = truthValue P) (hQ : v result = truthValue Q) :
    Runs Z (Routine.orFlag flag result) v (Function.update v flag (truthValue (P ∨ Q))) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  by_cases hq : Q
  · have hr : v result ≠ 0 := by rw [hQ]; simp [truthValue, hq]
    simpa [Routine.orFlag, truthValue, hq] using
      (Runs.setOne hI flag v).branchZero_nonzero (A := Routine.skip) hI result hr
  · have hr : v result = 0 := by simpa [truthValue, hq] using hQ
    have h := (runs_skip hI0 Z v).branchZero_zero (B := Routine.setOne flag) hI result hr
    have he : Function.update v flag (truthValue (P ∨ Q)) = v := by
      simp only [hq, or_false]
      rw [← hP, Function.update_eq_self]
    simpa only [Routine.orFlag, he] using h

end Pigeonhole_Principle.OracleCounter.Routine
