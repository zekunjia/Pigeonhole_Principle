module

public import Pigeonhole_Principle.OracleMultitapeCompiledPaths
public import Pigeonhole_Principle.OracleCounterRoutineNumerics

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

variable {r p : ℕ} {M : Type u} [ExpArith M] {Z : Set M}

theorem compileTable_halt_zero (hI0 : ModelsISigma 0 M ∅)
    (P : OracleCounter.CodedProgram r M) (symbols : Fin r → Symbol) :
    (compileTable P).lookup (encodeState (.main 0)) symbols = .halt := by
  rw [compileTable_lookup hI0 P _ (encodeState_lt_compileTable hI0 P 0 zero_le).1]
  simp [numericCompile, decode_encodeState hI0, compile, Instruction.mapControls]

theorem compiled_loadedRoutine_path (hI : ModelsOracleISigma 1 M Z)
    (R : OracleCounter.Routine r)
    (xs : List (Fin r × UniformBoundedFunction.{u} p)) (w : Fin p → M)
    (v out : Fin r → M)
    (h : R.Runs Z (OracleCounter.UniformExecutable.loadedRegisters w xs v) out) :
    let U := R.uniform.loadList xs
    ∃ K C N : M,
      CodedOraclePath.IsPath (EncodedStep Z (compileTable (U.program.eval w))) K C N
        (encode (numericRepresent ⟨U.entry.eval w, v⟩))
        (encode (numericRepresent ⟨0, out⟩)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨K, C, N, hp⟩ := h.loadedNumericPath hI xs w
  have hentry := OracleCounter.UniformExecutable.entry_le_length_loadList R.uniform xs w
    (R.uniform_entry_le_length w)
  have hb : mUnpair1 (OracleCounter.encodeNumeric ⟨(R.uniform.loadList xs).entry.eval w, v⟩) ≤
      sourceControlBound ((R.uniform.loadList xs).program.eval w) := by
    rw [OracleCounter.encodeNumeric, mUnpair1_mPair hI0]
    exact hentry.trans (le_self_add.trans le_self_add)
  obtain ⟨L, D, htarget, _, _⟩ := compile_coded_path hI _ K C N _ _ hp hb
  refine ⟨L, D, 2 * N, ?_⟩
  simpa only [representCode_encodeNumeric hI0] using htarget

end Pigeonhole_Principle.OracleMultitape
