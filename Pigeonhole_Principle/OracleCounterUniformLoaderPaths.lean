module

public import Pigeonhole_Principle.OracleCounterUniformLinking

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.UniformExecutable

open ExpArith

universe u

variable {r p : ℕ} {M : Type u} [ExpArith M] {Z : Set M}

noncomputable def loadedRegisters (w : Fin p → M) :
    List (Fin r × UniformBoundedFunction.{u} p) → (Fin r → M) → (Fin r → M)
  | [], v => v
  | (i, A) :: xs, v => loadedRegisters w xs (Function.update v i (v i + A.eval w))

noncomputable def loadingTime (w : Fin p → M) :
    List (Fin r × UniformBoundedFunction.{u} p) → M
  | [] => 0
  | (_, A) :: xs => A.eval w + loadingTime w xs

theorem loadList_path (hI : ModelsOracleISigma 1 M Z) (P : UniformExecutable.{u} r p)
    (xs : List (Fin r × UniformBoundedFunction.{u} p)) (w : Fin p → M)
    (v out : Fin r → M) (K C N : M)
    (h : CodedOraclePath.IsPath (EncodedNumericStep Z (P.program.eval w)) K C N
      (encodeNumeric ⟨P.entry.eval w, loadedRegisters w xs v⟩) (encodeNumeric ⟨0, out⟩)) :
    ∃ L D : M, CodedOraclePath.IsPath (EncodedNumericStep Z ((P.loadList xs).program.eval w))
      L D (loadingTime w xs + N) (encodeNumeric ⟨(P.loadList xs).entry.eval w, v⟩)
      (encodeNumeric ⟨0, out⟩) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  induction xs generalizing v with
  | nil => exact ⟨K, C, by simpa only [loadList, loadingTime, loadedRegisters, zero_add] using h⟩
  | cons x xs ih =>
      rcases x with ⟨i, A⟩
      obtain ⟨L, D, hb⟩ := ih (Function.update v i (v i + A.eval w)) h
      obtain ⟨L', D', hp⟩ := path_prependLoader hI i (A.eval w)
        ((P.loadList xs).program.eval w) ((P.loadList xs).entry.eval w) v L D
        (loadingTime w xs + N) (encodeNumeric ⟨0, out⟩) hb
      refine ⟨L', D', ?_⟩
      simpa only [loadList, load, UniformCodedProgram.eval_prependLoader,
        eval_loaderEntryFunction, loadingTime, add_assoc,
        shiftConfigurationCode_encode hI0, shiftConfiguration, shiftControl_zero] using hp

end Pigeonhole_Principle.OracleCounter.UniformExecutable
