module

public import Pigeonhole_Principle.OracleCounterRelocation

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {r : ℕ}

theorem controlOne_eq {n : ℕ} (hn : 0 < n) :
    (1 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := by
  apply Fin.ext
  simp only [Fin.val_one', Fin.val_succ, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem controlOne_ne_zero {n : ℕ} (hn : 0 < n) : (1 : Fin (n + 1)) ≠ 0 := by
  rw [controlOne_eq hn]
  exact Fin.succ_ne_zero _

def rightMap (a b : ℕ) : Fin (b + 1) → Fin (a + b + 1) :=
  Fin.cases 0 (fun q ↦ (Fin.natAdd a q).succ)

def leftMap (A B : Routine r) : Fin (A.size + 1) → Fin (A.size + B.size + 1) :=
  Fin.cases (rightMap A.size B.size B.entry) (fun q ↦ (q.castAdd B.size).succ)

@[reducible] def seq (A B : Routine r) : Routine r where
  size := A.size + B.size
  program := Fin.addCases (fun q ↦ (A.program q).mapControls (leftMap A B))
    (fun q ↦ (B.program q).mapControls (rightMap A.size B.size))
  entry := leftMap A B A.entry

theorem seq_fits_left (A B : Routine r) : Fits A.program (A.seq B).program (leftMap A B) := by
  intro q
  exact ⟨q.castAdd B.size, rfl, by simp [seq]⟩

theorem seq_fits_right (A B : Routine r) :
    Fits B.program (A.seq B).program (rightMap A.size B.size) := by
  intro q
  exact ⟨Fin.natAdd A.size q, rfl, by simp [seq, Fin.addCases_right]⟩

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem Runs.seq (hI : ModelsOracleISigma 1 M Z) {A B : Routine r} {v w z : Fin r → M}
    (hA : Runs Z A v w) (hB : Runs Z B w z) : Runs Z (A.seq B) v z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hA' := hA.relocate hI (leftMap A B) (seq_fits_left A B)
  have hB' := hB.relocate hI (rightMap A.size B.size) (seq_fits_right A B)
  exact hA'.trans hI0 hB'

def whileMap (B : Routine r) : Fin (B.size + 1) → Fin (1 + B.size + 1) :=
  Fin.cases 1 (fun q ↦ (Fin.natAdd 1 q).succ)

@[reducible] def «while» (i : Fin r) (B : Routine r) : Routine r where
  size := 1 + B.size
  program := Fin.addCases (fun _ : Fin 1 ↦ .dec i (whileMap B B.entry) 0)
    (fun q ↦ (B.program q).mapControls (whileMap B))
  entry := 1

theorem while_header (i : Fin r) (B : Routine r) :
    («while» i B).program ⟨0, by change 0 < 1 + B.size; omega⟩ =
      .dec i (whileMap B B.entry) 0 := rfl

theorem while_one_eq (B : Routine r) :
    (1 : Fin (1 + B.size + 1)) = (⟨0, by omega⟩ : Fin (1 + B.size)).succ := by
  apply Fin.ext
  simp only [Fin.val_one', Fin.val_succ, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem while_fits (i : Fin r) (B : Routine r) :
    Fits B.program («while» i B).program (whileMap B) := by
  intro q
  exact ⟨Fin.natAdd 1 q, rfl, by simp [«while», Fin.addCases_right]⟩

theorem runs_while_body (hI : ModelsOracleISigma 1 M Z) (i : Fin r)
    {B : Routine r} {v w : Fin r → M} (hB : Runs Z B v w) :
    ActiveReaches Z («while» i B).program ⟨whileMap B B.entry, v⟩ ⟨1, w⟩ :=
  hB.relocate hI (whileMap B) (while_fits i B)

theorem while_zero_step (i : Fin r) (B : Routine r) (v : Fin r → M) (hv : v i = 0) :
    Step Z («while» i B).program ⟨1, v⟩ ⟨0, v⟩ := by
  classical
  change (⟨0, v⟩ : Configuration r (1 + B.size) M) =
    next (n := 1 + B.size) Z («while» i B).program ⟨1, v⟩
  rw [while_one_eq B, next_succ, while_header]
  simp [execute, hv]

theorem while_nonzero_step (i : Fin r) (B : Routine r) (v : Fin r → M) (hv : v i ≠ 0) :
    Step Z («while» i B).program ⟨1, v⟩
      ⟨whileMap B B.entry, Function.update v i (subM (v i) 1)⟩ := by
  classical
  change (⟨whileMap B B.entry, Function.update v i (subM (v i) 1)⟩ :
    Configuration r (1 + B.size) M) =
      next (n := 1 + B.size) Z («while» i B).program ⟨1, v⟩
  rw [while_one_eq B, next_succ, while_header]
  simp [execute, hv]

end Pigeonhole_Principle.OracleCounter.Routine
