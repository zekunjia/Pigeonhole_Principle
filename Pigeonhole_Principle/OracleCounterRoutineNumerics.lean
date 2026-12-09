module

public import Pigeonhole_Principle.OracleCounterRoutines
public import Pigeonhole_Principle.OracleCounterUniformLoaderPaths

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

variable {r n p : ℕ} {M : Type u} [ExpArith M] {Z : Set M}

theorem encodedStep_toCoded (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : Program r n) (a b : M) (h : EncodedStep Z P a b) :
    EncodedNumericStep Z P.toCoded a b := by
  rcases h with ⟨c, hc, hd⟩
  refine ⟨c.toNumeric, hc, ?_⟩
  rw [next_toCoded hI0]
  exact hd

namespace Routine

noncomputable def uniform (R : Routine r) : UniformExecutable.{u} r p :=
  ⟨(finiteProgramFunction R.program).comp Fin.elim0, .const R.entry.val⟩

@[simp] theorem eval_uniform_program (R : Routine r) (w : Fin p → M) :
    (R.uniform.program.eval w) = R.program.toCoded := by
  rw [uniform, UniformCodedProgram.eval_comp]
  congr 1
  ext i
  exact i.elim0

@[simp] theorem eval_uniform_entry (R : Routine r) (w : Fin p → M) :
    R.uniform.entry.eval w = (R.entry.val : M) := by simp [uniform]

theorem uniform_entry_le_length (R : Routine r) (w : Fin p → M) :
    R.uniform.entry.eval w ≤ (R.uniform.program.eval w).length := by
  rw [eval_uniform_entry, eval_uniform_program, Program.toCoded_length]
  exact_mod_cast Nat.lt_succ_iff.mp R.entry.isLt

theorem Runs.numericPath (hI0 : ModelsISigma 0 M ∅) {R : Routine r} {v out : Fin r → M}
    (h : Runs Z R v out) :
    ∃ K C N : M, CodedOraclePath.IsPath (EncodedNumericStep Z R.program.toCoded) K C N
      (encodeNumeric ⟨(R.entry.val : M), v⟩) (encodeNumeric ⟨0, out⟩) := by
  obtain ⟨K, C, N, hp⟩ := ActiveReaches.path h
  refine ⟨K, C, N, hp.1, hp.2.1, ?_, ?_⟩
  · simpa only [encode, encodeNumeric, Fin.val_zero, Nat.cast_zero] using hp.2.2.1
  · intro j hj
    exact encodedStep_toCoded hI0 Z R.program _ _ (hp.2.2.2 j hj).1

theorem Runs.loadedNumericPath (hI : ModelsOracleISigma 1 M Z) {R : Routine r}
    (xs : List (Fin r × UniformBoundedFunction.{u} p)) (w : Fin p → M)
    {v out : Fin r → M}
    (h : Runs Z R (UniformExecutable.loadedRegisters w xs v) out) :
    ∃ K C N : M,
      CodedOraclePath.IsPath (EncodedNumericStep Z ((R.uniform.loadList xs).program.eval w))
        K C N (encodeNumeric ⟨(R.uniform.loadList xs).entry.eval w, v⟩) (encodeNumeric ⟨0, out⟩) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨K, C, N, hp⟩ := h.numericPath hI0
  have hp' : CodedOraclePath.IsPath (EncodedNumericStep Z (R.uniform.program.eval w)) K C N
      (encodeNumeric ⟨R.uniform.entry.eval w, UniformExecutable.loadedRegisters w xs v⟩)
      (encodeNumeric ⟨0, out⟩) := by
    simpa only [eval_uniform_program, eval_uniform_entry] using hp
  obtain ⟨L, D, hloaded⟩ := UniformExecutable.loadList_path hI R.uniform xs w v out K C N hp'
  exact ⟨L, D, UniformExecutable.loadingTime w xs + N, hloaded⟩

end Routine

namespace UniformExecutable

theorem entry_le_length_load (P : UniformExecutable.{u} r p) (i : Fin r)
    (A : UniformBoundedFunction.{u} p) (w : Fin p → M)
    (h : P.entry.eval w ≤ (P.program.eval w).length) :
    (P.load i A).entry.eval w ≤ ((P.load i A).program.eval w).length := by
  rw [load, eval_loaderEntryFunction, UniformCodedProgram.eval_prependLoader, prependLoader_length]
  by_cases ha : A.eval w = 0
  · simpa [loaderEntry, ha] using h
  · have hp : 0 < A.eval w := lt_of_le_of_ne zero_le (Ne.symm ha)
    have h1 : (1 : M) ≤ A.eval w := by simpa only [zero_add] using add_one_le_iff.mpr hp
    simpa only [loaderEntry, ha, ite_false] using h1.trans le_self_add

theorem entry_le_length_loadList (P : UniformExecutable.{u} r p)
    (xs : List (Fin r × UniformBoundedFunction.{u} p)) (w : Fin p → M)
    (h : P.entry.eval w ≤ (P.program.eval w).length) :
    (P.loadList xs).entry.eval w ≤ ((P.loadList xs).program.eval w).length := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact entry_le_length_load (P.loadList xs) x.1 x.2 w ih

end UniformExecutable

end Pigeonhole_Principle.OracleCounter
