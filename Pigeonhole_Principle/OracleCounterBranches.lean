module

public import Pigeonhole_Principle.OracleCounterAssembler

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {r : ℕ}

def branchLeft (k : ℕ) (A B : Routine r) :
    Fin (A.size + 1) → Fin (k + (A.size + B.size) + 1) :=
  Fin.cases 0 (fun q ↦ (Fin.natAdd k (q.castAdd B.size)).succ)

def branchRight (k : ℕ) (A B : Routine r) :
    Fin (B.size + 1) → Fin (k + (A.size + B.size) + 1) :=
  Fin.cases 0 (fun q ↦ (Fin.natAdd k (Fin.natAdd A.size q)).succ)

@[reducible] def branchQuery (i : Fin r) (yes no : Routine r) : Routine r where
  size := 1 + (yes.size + no.size)
  program := Fin.addCases
    (fun _ : Fin 1 ↦ .query i (branchLeft 1 yes no yes.entry) (branchRight 1 yes no no.entry))
    (Fin.addCases (fun q ↦ (yes.program q).mapControls (branchLeft 1 yes no))
      (fun q ↦ (no.program q).mapControls (branchRight 1 yes no)))
  entry := 1

theorem branchQuery_header (i : Fin r) (A B : Routine r) :
    (branchQuery i A B).program ⟨0, by change 0 < 1 + (A.size + B.size); omega⟩ =
      .query i (branchLeft 1 A B A.entry) (branchRight 1 A B B.entry) := rfl

theorem branchQuery_fits_left (i : Fin r) (A B : Routine r) :
    Fits A.program (branchQuery i A B).program (branchLeft 1 A B) := by
  intro q
  exact ⟨Fin.natAdd 1 (q.castAdd B.size), rfl,
    by simp [branchQuery, Fin.addCases_right]⟩

theorem branchQuery_fits_right (i : Fin r) (A B : Routine r) :
    Fits B.program (branchQuery i A B).program (branchRight 1 A B) := by
  intro q
  exact ⟨Fin.natAdd 1 (Fin.natAdd A.size q), rfl,
    by simp [branchQuery, Fin.addCases_right]⟩

def restoreState (A B : Routine r) : Fin (2 + (A.size + B.size) + 1) :=
  (⟨1, by omega⟩ : Fin (2 + (A.size + B.size))).succ

@[reducible] def branchZero (i : Fin r) (zero nonzero : Routine r) : Routine r where
  size := 2 + (zero.size + nonzero.size)
  program := Fin.addCases
    (fun q : Fin 2 ↦ Fin.cases
      (.dec i (restoreState zero nonzero) (branchLeft 2 zero nonzero zero.entry))
      (fun _ ↦ .inc i (branchRight 2 zero nonzero nonzero.entry)) q)
    (Fin.addCases (fun q ↦ (zero.program q).mapControls (branchLeft 2 zero nonzero))
      (fun q ↦ (nonzero.program q).mapControls (branchRight 2 zero nonzero)))
  entry := 1

theorem branchZero_header (i : Fin r) (A B : Routine r) :
    (branchZero i A B).program ⟨0, by change 0 < 2 + (A.size + B.size); omega⟩ =
      .dec i (restoreState A B) (branchLeft 2 A B A.entry) := rfl

theorem branchZero_restore (i : Fin r) (A B : Routine r) :
    (branchZero i A B).program ⟨1, by change 1 < 2 + (A.size + B.size); omega⟩ =
      .inc i (branchRight 2 A B B.entry) := rfl

theorem branchZero_fits_left (i : Fin r) (A B : Routine r) :
    Fits A.program (branchZero i A B).program (branchLeft 2 A B) := by
  intro q
  exact ⟨Fin.natAdd 2 (q.castAdd B.size), rfl,
    by simp [branchZero, Fin.addCases_right]⟩

theorem branchZero_fits_right (i : Fin r) (A B : Routine r) :
    Fits B.program (branchZero i A B).program (branchRight 2 A B) := by
  intro q
  exact ⟨Fin.natAdd 2 (Fin.natAdd A.size q), rfl,
    by simp [branchZero, Fin.addCases_right]⟩

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem Runs.branchQuery_yes (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    {A B : Routine r} {v w : Fin r → M} (hi : v i ∈ Z) (hA : Runs Z A v w) :
    Runs Z (branchQuery i A B) v w := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hs : ActiveReaches Z (branchQuery i A B).program ⟨1, v⟩
      ⟨branchLeft 1 A B A.entry, v⟩ := by
    apply ActiveReaches.single hI0 (controlOne_ne_zero (by
      change 0 < 1 + (A.size + B.size)
      omega))
    change _ = next Z (branchQuery i A B).program ⟨1, v⟩
    rw [controlOne_eq (show 0 < (branchQuery i A B).size by
      change 0 < 1 + (A.size + B.size); omega), next_succ, branchQuery_header]
    simp [execute, hi]
  exact hs.trans hI0 (hA.relocate hI (branchLeft 1 A B) (branchQuery_fits_left i A B))

theorem Runs.branchQuery_no (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    {A B : Routine r} {v w : Fin r → M} (hi : v i ∉ Z) (hB : Runs Z B v w) :
    Runs Z (branchQuery i A B) v w := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hs : ActiveReaches Z (branchQuery i A B).program ⟨1, v⟩
      ⟨branchRight 1 A B B.entry, v⟩ := by
    apply ActiveReaches.single hI0 (controlOne_ne_zero (by
      change 0 < 1 + (A.size + B.size)
      omega))
    change _ = next Z (branchQuery i A B).program ⟨1, v⟩
    rw [controlOne_eq (show 0 < (branchQuery i A B).size by
      change 0 < 1 + (A.size + B.size); omega), next_succ, branchQuery_header]
    simp [execute, hi]
  exact hs.trans hI0 (hB.relocate hI (branchRight 1 A B) (branchQuery_fits_right i A B))

theorem Runs.branchZero_zero (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    {A B : Routine r} {v w : Fin r → M} (hi : v i = 0) (hA : Runs Z A v w) :
    Runs Z (branchZero i A B) v w := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hs : ActiveReaches Z (branchZero i A B).program ⟨1, v⟩
      ⟨branchLeft 2 A B A.entry, v⟩ := by
    apply ActiveReaches.single hI0 (controlOne_ne_zero (by
      change 0 < 2 + (A.size + B.size)
      omega))
    change _ = next Z (branchZero i A B).program ⟨1, v⟩
    rw [controlOne_eq (show 0 < (branchZero i A B).size by
      change 0 < 2 + (A.size + B.size); omega), next_succ, branchZero_header]
    simp [execute, hi]
  exact hs.trans hI0 (hA.relocate hI (branchLeft 2 A B) (branchZero_fits_left i A B))

theorem Runs.branchZero_nonzero (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    {A B : Routine r} {v w : Fin r → M} (hi : v i ≠ 0) (hB : Runs Z B v w) :
    Runs Z (branchZero i A B) v w := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let v' := Function.update v i (subM (v i) 1)
  have hs : ActiveReaches Z (branchZero i A B).program ⟨1, v⟩ ⟨restoreState A B, v'⟩ := by
    apply ActiveReaches.single hI0 (controlOne_ne_zero (by
      change 0 < 2 + (A.size + B.size)
      omega))
    change _ = next Z (branchZero i A B).program ⟨1, v⟩
    rw [controlOne_eq (show 0 < (branchZero i A B).size by
      change 0 < 2 + (A.size + B.size); omega), next_succ, branchZero_header]
    simp [execute, hi, v']
  have hone : (1 : M) ≤ v i := by
    simpa only [zero_add] using add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm hi))
  have he : Function.update v' i (v' i + 1) = v := by
    simp only [v', Function.update_self, Function.update_idem, subM_add_cancel hone,
      Function.update_eq_self]
  have hs' : ActiveReaches Z (branchZero i A B).program ⟨restoreState A B, v'⟩
      ⟨branchRight 2 A B B.entry, v⟩ := by
    apply ActiveReaches.single hI0 (by
      change (⟨1, by omega⟩ : Fin (2 + (A.size + B.size))).succ ≠ 0
      exact Fin.succ_ne_zero _)
    change _ = next Z (branchZero i A B).program ⟨restoreState A B, v'⟩
    rw [restoreState, next_succ, branchZero_restore]
    simp only [execute_inc, he]
  exact (hs.trans hI0 hs').trans hI0
    (hB.relocate hI (branchRight 2 A B) (branchZero_fits_right i A B))

end Pigeonhole_Principle.OracleCounter.Routine
