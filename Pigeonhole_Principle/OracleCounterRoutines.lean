module

public import Pigeonhole_Principle.OracleCounterActivePaths

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

structure Routine (r : ℕ) where
  size : ℕ
  program : Program r size
  entry : Fin (size + 1)

namespace Routine

open ExpArith

variable {r : ℕ} {M : Type*} [ExpArith M]

def Runs (Z : Set M) (R : Routine r) (v w : Fin r → M) : Prop :=
  ActiveReaches Z R.program ⟨R.entry, v⟩ ⟨0, w⟩

theorem Runs.reaches {Z : Set M} {R : Routine r} {v w : Fin r → M}
    (h : Runs Z R v w) : Reaches Z R.program ⟨R.entry, v⟩ ⟨0, w⟩ := ActiveReaches.reaches h

def skip : Routine r := ⟨0, Fin.elim0, 0⟩

def inc (i : Fin r) : Routine r := ⟨1, fun _ ↦ .inc i 0, 1⟩

def dec (i : Fin r) : Routine r := ⟨1, fun _ ↦ .dec i 0 0, 1⟩

theorem runs_skip (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (v : Fin r → M) :
    Runs Z skip v v := ActiveReaches.refl hI0 _

theorem runs_inc (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (i : Fin r) (v : Fin r → M) :
    Runs Z (inc i) v (Function.update v i (v i + 1)) := by
  apply ActiveReaches.single hI0 (by change (1 : Fin 2) ≠ 0; decide)
  rfl

theorem runs_dec (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (i : Fin r) (v : Fin r → M) :
    Runs Z (dec i) v (Function.update v i (subM (v i) 1)) := by
  classical
  apply ActiveReaches.single hI0 (by change (1 : Fin 2) ≠ 0; decide)
  change (⟨0, Function.update v i (subM (v i) 1)⟩ : Configuration r 1 M) =
    execute Z (.dec i 0 0) ⟨1, v⟩
  rw [execute_dec]
  by_cases h : v i = 0
  · simp [h, subM_eq_zero_of_le (show (0 : M) ≤ 1 from zero_le)]
  · simp [h]

end Routine

end Pigeonhole_Principle.OracleCounter
