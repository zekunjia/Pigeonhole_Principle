module

public import Pigeonhole_Principle.OracleMultitapeRuns
public import Pigeonhole_Principle.OracleCounterDivergence

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

universe u

variable {r : ℕ} {M : Type u} [ExpArith M] {Z : Set M}

theorem ActivePrefixes.numeric_nonzero_path (hI : ModelsOracleISigma 1 M Z)
    {R : Routine r} {v : Fin r → M} (h : ActivePrefixes Z R v) (N : M) :
    ∃ (c : Configuration r R.size M) (K C : M),
      c.pc ≠ 0 ∧
      CodedOraclePath.IsPath (EncodedNumericStep Z R.program.toCoded) K C N
        (encodeNumeric ⟨(R.entry.val : M), v⟩) (encodeNumeric c.toNumeric) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨d, t, ht, hlong⟩ := h (N + 1)
  have hN : N < traceLength t := (ExpArith.lt_add_one N).trans_le hlong
  obtain ⟨c, hc⟩ := ht.1.configuration_at hN.le
  have hc0 : c.pc ≠ 0 := by
    intro hz
    have hh := ht.2 N hN
    rw [← hc, encode, mUnpair1_mPair hI0, hz] at hh
    exact hh (by simp)
  have hF : Delta0Function (fun w : Fin 2 → M ↦ atTime t (w 0)) :=
    .seq hI0 (.const (traceWidth t)) (.const (traceData t)) (.var 0)
  obtain ⟨K, C, hp, _⟩ := CodedOraclePath.exists_path hI
    (.of_delta0 (hF.eq (.var 1))) (EncodedNumericStep Z R.program.toCoded) N
    (fun j hj ↦ encodedStep_toCoded hI0 Z R.program _ _ (ht.1.2.2.2 j (hj.trans hN)))
  refine ⟨c, K, C, hc0, ?_⟩
  simpa only [ht.1.2.1, ← hc, encode, encodeNumeric, Configuration.toNumeric] using hp

end Pigeonhole_Principle.OracleCounter.Routine

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

variable {r p : ℕ} {M : Type u} [ExpArith M] {Z : Set M}

theorem machineTable_compileExecutableCode (hI0 : ModelsISigma 0 M ∅)
    (U : OracleCounter.UniformExecutable.{u} (r + 1) p) (w : Fin p → M) :
    machineTable r ((compileExecutableCode U).eval w) = compileTable (U.program.eval w) := by
  simp [machineTable, eval_compileExecutableCode, mUnpair2_mPair hI0,
    CodedProgram.decode_encode hI0]

theorem initial_compileExecutableCode (hI0 : ModelsISigma 0 M ∅)
    (U : OracleCounter.UniformExecutable.{u} (r + 1) p) (w : Fin p → M) (x : M) :
    initial r ((compileExecutableCode U).eval w) x =
      numericRepresent ⟨U.entry.eval w, inputRegisters r x⟩ := by
  simp [initial, eval_compileExecutableCode, mUnpair1_mPair hI0,
    numericRepresent, represent, Configuration.mapControl]

theorem compileTable_not_halt (hI0 : ModelsISigma 0 M ∅)
    (P : OracleCounter.CodedProgram r M) (pc : M) (hpc : pc ≠ 0)
    (hbound : pc ≤ sourceControlBound P) (symbols : Fin r → Symbol) :
    (compileTable P).lookup (encodeState (.main pc)) symbols ≠ .halt := by
  rw [compileTable_lookup hI0 P _ (encodeState_lt_compileTable hI0 P pc hbound).1]
  simp only [numericCompile, decode_encodeState hI0, compile, hpc, ite_false]
  cases P.lookup pc <;> simp [Instruction.mapControls]

noncomputable def loadedRoutineIndex (R : OracleCounter.Routine (r + 1))
    (i : Fin (r + 1)) : UniformBoundedFunction.{u} 1 :=
  compileExecutableCode (R.uniform.load i (.var 0))

theorem loadedRoutineIndex_computes (hI : ModelsOracleISigma 1 M Z)
    (R : OracleCounter.Routine (r + 1)) (i : Fin (r + 1)) (a x : M)
    (out : Fin (r + 1) → M)
    (h : R.Runs Z (Function.update (inputRegisters r x) i ((inputRegisters r x) i + a)) out) :
    Computes r Z ((loadedRoutineIndex R i).eval ![a]) x (out 0) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let U : OracleCounter.UniformExecutable.{u} (r + 1) 1 := R.uniform.load i (.var 0)
  have hloaded : R.Runs Z
      (OracleCounter.UniformExecutable.loadedRegisters ![a] [(i, UniformBoundedFunction.var 0)]
        (inputRegisters r x)) out := by
    simpa only [OracleCounter.UniformExecutable.loadedRegisters,
      UniformBoundedFunction.eval_var, Matrix.cons_val_zero] using h
  obtain ⟨K, C, N, hp⟩ := compiled_loadedRoutine_path hI R
    [(i, UniformBoundedFunction.var 0)] ![a] (inputRegisters r x) out hloaded
  have hp' : CodedOraclePath.IsPath (EncodedStep Z (compileTable (U.program.eval ![a])))
      K C N (encode (numericRepresent ⟨U.entry.eval ![a], inputRegisters r x⟩))
      (encode (numericRepresent ⟨0, out⟩)) := hp
  apply computes_of_path hI0 (a := encode (numericRepresent ⟨0, out⟩))
  · simpa only [loadedRoutineIndex, machineTable_compileExecutableCode hI0,
      initial_compileExecutableCode hI0] using hp'
  · change (machineTable r ((compileExecutableCode U).eval ![a])).lookup
      (decode (encode (numericRepresent ⟨0, out⟩))).state _ = .halt
    rw [machineTable_compileExecutableCode hI0, decode_encode hI0]
    exact compileTable_halt_zero hI0 _ _
  · rw [decode_encode hI0]
    rfl

theorem loadedRoutineIndex_not_computes (hI : ModelsOracleISigma 1 M Z)
    (R : OracleCounter.Routine (r + 1)) (i : Fin (r + 1)) (a x : M)
    (h : OracleCounter.Routine.ActivePrefixes Z R
      (Function.update (inputRegisters r x) i ((inputRegisters r x) i + a))) (y : M) :
    ¬ Computes r Z ((loadedRoutineIndex R i).eval ![a]) x y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let U : OracleCounter.UniformExecutable.{u} (r + 1) 1 := R.uniform.load i (.var 0)
  let P := OracleCounter.prependLoader i a R.program.toCoded (R.entry.val : M)
  have hP : U.program.eval ![a] = P := by
    simp [U, P, OracleCounter.UniformExecutable.load]
  have hentry : U.entry.eval ![a] = OracleCounter.loaderEntry a (R.entry.val : M) := by
    simp [U, OracleCounter.UniformExecutable.load]
  rintro ⟨t, ht⟩
  let N := traceLength t
  obtain ⟨c, K, C, hc0, hp⟩ := h.numeric_nonzero_path hI N
  obtain ⟨L, D, hload⟩ := OracleCounter.path_prependLoader hI i a R.program.toCoded
    (R.entry.val : M) (inputRegisters r x) K C N _ hp
  rw [OracleCounter.shiftConfigurationCode_encode hI0] at hload
  have hstart : mUnpair1
      (OracleCounter.encodeNumeric ⟨OracleCounter.loaderEntry a (R.entry.val : M),
        inputRegisters r x⟩) ≤ sourceControlBound P := by
    rw [OracleCounter.encodeNumeric, mUnpair1_mPair hI0]
    have hh := OracleCounter.UniformExecutable.entry_le_length_load R.uniform i
      (UniformBoundedFunction.var 0) (![a] : Fin 1 → M) (R.uniform_entry_le_length ![a])
    change U.entry.eval ![a] ≤ (U.program.eval ![a]).length at hh
    rw [hP, hentry] at hh
    exact hh.trans (le_self_add.trans le_self_add)
  have hend := sourcePath_controls hI0 Z P L D (a + N) _ _ hload hstart
    (a + N) le_rfl
  rw [hload.2.2.1, OracleCounter.encodeNumeric, mUnpair1_mPair hI0] at hend
  obtain ⟨E, F, htarget, _, _⟩ := compile_coded_path hI P L D (a + N) _ _ hload hstart
  simp only [representCode_encodeNumeric hI0] at htarget
  have hp' : CodedOraclePath.IsPath
      (EncodedStep Z (machineTable r ((loadedRoutineIndex R i).eval ![a]))) E F (2 * (a + N))
      (encode (initial r ((loadedRoutineIndex R i).eval ![a]) x))
      (encode (numericRepresent (OracleCounter.shiftConfiguration a c.toNumeric))) := by
    change CodedOraclePath.IsPath
      (EncodedStep Z (machineTable r ((compileExecutableCode U).eval ![a]))) E F (2 * (a + N))
      (encode (initial r ((compileExecutableCode U).eval ![a]) x)) _
    rw [machineTable_compileExecutableCode hI0, initial_compileExecutableCode hI0, hP, hentry]
    exact htarget
  have hlen : N ≤ 2 * (a + N) := by
    calc
      N ≤ a + N := le_add_self
      _ ≤ (a + N) + (a + N) := le_self_add
      _ = 2 * (a + N) := (two_mul _).symm
  have he := ht.1.path.final_eq_of_le hI0 (fun _ _ _ b c ↦ b.deterministic c)
    hp' hlen (ht.self_step hI0)
  have hhalt : Halted r ((loadedRoutineIndex R i).eval ![a])
      (encode (numericRepresent (OracleCounter.shiftConfiguration a c.toNumeric))) := by
    simpa only [he] using ht.2.1
  have hpc : (OracleCounter.shiftConfiguration a c.toNumeric).pc ≠ 0 := by
    rw [OracleCounter.shiftConfiguration]
    apply (OracleCounter.shiftControl_eq_zero a _).not.mpr
    intro hz
    exact hc0 (Fin.ext (Nat.cast_eq_zero.mp hz))
  change (machineTable r ((compileExecutableCode U).eval ![a])).lookup
      (decode (encode (numericRepresent (OracleCounter.shiftConfiguration a c.toNumeric)))).state
      _ = .halt at hhalt
  rw [machineTable_compileExecutableCode hI0, hP, decode_encode hI0] at hhalt
  exact compileTable_not_halt hI0 P _ hpc hend _ hhalt

end Pigeonhole_Principle.OracleMultitape
