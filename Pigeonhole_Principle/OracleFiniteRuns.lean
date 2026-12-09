module

public import Pigeonhole_Principle.OracleTraceCollection
public import Pigeonhole_Principle.OracleProgramInputs

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem exists_commonTrace_outputs {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {f : (Fin 1 → M) → M} (hf : Delta0Function f) (a p : M)
    (h : ∀ j < a, ∃ y : M, Computes Z p (f ![j]) y) :
    ∃ B T : M, IsTrace Z B T ∧ ∀ j < a, ∃ y < B, Value B T p (f ![j]) y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hrel : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      Run Z p (f ![v 0]) (mUnpair1 (v 1)) (mUnpair2 (v 1))) :=
    ((run_definable hI0 Z).comp
      ![fun _ : Fin 2 → M ↦ p, fun v ↦ f ![v 0],
        fun v ↦ mUnpair1 (v 1), fun v ↦ mUnpair2 (v 1)]
      (by intro j; fin_cases j
          · exact .const p
          · exact (hf.reindex ![0]).congr (fun v ↦ by
              congr 1
              funext j
              fin_cases j
              rfl)
          · exact .unpairLeft hI0 (.var 1)
          · exact .unpairRight hI0 (.var 1))).congr (fun _ ↦ Iff.rfl)
  obtain ⟨Q, hQ⟩ := OracleSigmaDefinable.uniformBound
    (OracleArithDefinable.of_delta0 hrel) hI a (by
      intro j hj
      obtain ⟨y, hy⟩ := h j hj
      obtain ⟨t, ht⟩ := (computes_iff_exists_run hI0 Z p (f ![j]) y).mp hy
      refine ⟨mPair y t, ?_⟩
      change Run Z p (f ![j]) (mUnpair1 (mPair y t)) (mUnpair2 (mPair y t))
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using ht)
  obtain ⟨c, _hc, hcs⟩ := OracleDelta0Definable.exists_seq_code hrel
    (ModelsOracleISigma.zero hI) Q a (by
      intro j hj
      obtain ⟨q, hq, hrun⟩ := hQ j hj
      exact ⟨q, lt_trans hq (lt_exp2 Q), hrun⟩)
  have hftrace : Delta0Function (fun v : Fin 1 → M ↦ mUnpair2 (seqAt Q c (v 0))) :=
    .unpairRight hI0 (.seq hI0 (.const Q) (.const c) (.var 0))
  obtain ⟨d, _hd, hds⟩ := hftrace.exists_seq_code hI0 Q a
    (fun j _ ↦ lt_of_le_of_lt (mUnpair2_le hI0 _) (seqAt_lt hI0 Q c j))
  have hruns (j : M) (hj : j < a) :
      Run Z p (f ![j]) (mUnpair1 (seqAt Q c j)) (seqAt Q d j) := by
    rw [hds j hj]
    exact hcs j hj
  obtain ⟨B, T, hT, hvalues⟩ := coded_trace_union hI0 Q d a (fun j hj ↦ (hruns j hj).1)
  refine ⟨B, T, hT, fun j hj ↦ ?_⟩
  have hv := hvalues j hj p (f ![j]) (mUnpair1 (seqAt Q c j)) (hruns j hj).2
  exact ⟨_, hv.output_lt hI0, hv⟩

end Pigeonhole_Principle.OracleProgram
