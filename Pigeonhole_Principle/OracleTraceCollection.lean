module

public import Pigeonhole_Principle.OracleProgramFormula
public import Pigeonhole_Principle.OracleTraceUnions

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def Run (Z : Set M) (p x y t : M) : Prop :=
  IsTrace Z (mUnpair1 t) (mUnpair2 t) ∧ Value (mUnpair1 t) (mUnpair2 t) p x y

noncomputable def runPredicate : UniformOraclePredicate.{u} 4 :=
  (tracePredicate.comp ![.unpairLeft (.var 3), .unpairRight (.var 3)]).and
    (valueAt (.unpairLeft (.var 3)) (.unpairRight (.var 3)) (.var 0) (.var 1) (.var 2))

@[simp] theorem eval_runPredicate (Z : Set M) (v : Fin 4 → M) :
    runPredicate.eval Z v ↔ Run Z (v 0) (v 1) (v 2) (v 3) := by
  simp [runPredicate, Run]

theorem run_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 4 → M ↦ Run Z (v 0) (v 1) (v 2) (v 3)) :=
  (runPredicate.definable hI0 Z).congr (eval_runPredicate Z)

theorem computes_iff_exists_run (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (p x y : M) :
    Computes Z p x y ↔ ∃ t : M, Run Z p x y t := by
  constructor
  · rintro ⟨B, T, ht, hv⟩
    refine ⟨mPair B T, ?_⟩
    simpa only [Run, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro ht hv
  · rintro ⟨t, ht⟩
    exact ⟨mUnpair1 t, mUnpair2 t, ht⟩

theorem computes_sigma1 (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleSigmaDefinable 1 Z (fun v : Fin 3 → M ↦ Computes Z (v 0) (v 1) (v 2)) := by
  have h : OracleSigmaDefinable 1 Z (fun v : Fin 4 → M ↦ Run Z (v 0) (v 1) (v 2) (v 3)) :=
    OracleArithDefinable.of_delta0 (run_definable hI0 Z)
  exact (OracleSigmaDefinable.ex h).congr (fun v ↦ (computes_iff_exists_run hI0 Z _ _ _).symm)

theorem exists_commonTrace {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {f : (Fin 1 → M) → M} (hf : Delta0Function f) (a p y : M)
    (h : ∀ j < a, Computes Z p (f ![j]) y) :
    ∃ B T : M, IsTrace Z B T ∧ ∀ j < a, Value B T p (f ![j]) y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hrel : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ Run Z p (f ![v 0]) y (v 1)) :=
    ((run_definable hI0 Z).comp
      ![fun _ : Fin 2 → M ↦ p, fun v ↦ f ![v 0], fun _ ↦ y, fun v ↦ v 1]
      (by intro j; fin_cases j
          · exact .const p
          · exact (hf.reindex ![0]).congr (fun v ↦ by
              congr 1
              funext j
              fin_cases j
              rfl)
          · exact .const y
          · exact .var 1)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨Q, hQ⟩ := OracleSigmaDefinable.uniformBound
    (OracleArithDefinable.of_delta0 hrel) hI a (by
      intro j hj
      exact (computes_iff_exists_run hI0 Z p (f ![j]) y).mp (h j hj))
  obtain ⟨c, _hc, hcs⟩ := OracleDelta0Definable.exists_seq_code hrel
    (ModelsOracleISigma.zero hI) Q a (by
      intro j hj
      obtain ⟨t, ht, hrun⟩ := hQ j hj
      exact ⟨t, lt_trans ht (lt_exp2 Q), hrun⟩)
  have hruns (j : M) (hj : j < a) : Run Z p (f ![j]) y (seqAt Q c j) := hcs j hj
  obtain ⟨B, T, hT, hvalues⟩ := coded_trace_union hI0 Q c a (fun j hj ↦ (hruns j hj).1)
  exact ⟨B, T, hT, fun j hj ↦ hvalues j hj p (f ![j]) y (hruns j hj).2⟩

end Pigeonhole_Principle.OracleProgram
