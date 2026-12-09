module

public import Pigeonhole_Principle.OracleIdealModels
public import Pigeonhole_Principle.OraclePiCertificateCompiler

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith

universe u

variable {M : Type u} [ExpArith M] {Z A Y : Set M}

theorem exists_same_certificates (hI : ModelsOracleISigma 1 M Z)
    (hA : OracleDeltaOneSet Z A) (e : M) :
    ∃ e' : M, ∀ i σ w : M, Cert e' Z i σ w ↔ Cert e A i σ w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hP := Certificate.holds_pi1 hI0 OracleProgram.rejectionFormula
    OracleProgram.rejectionFormula_delta0 A
  have hPe : OraclePiDefinable 1 A (fun v : Fin 3 → M ↦ Cert e A (v 0) (v 1) (v 2)) := by
    have h := hP.comp ![fun _ : Fin 3 → M ↦ e,
      fun v ↦ v 0, fun v ↦ v 1, fun v ↦ v 2]
      (by intro j; fin_cases j
          · exact .const e
          · exact .var 0
          · exact .var 1
          · exact .var 2)
    exact h.congr (fun _ ↦ Iff.rfl)
  exact OraclePiDefinable.exists_certificateProgram hI
    (OraclePiDefinable.changeOracle hPe hI hA)

theorem Rand.of_deltaOne (hr : Rand Y Z) (hI : ModelsOracleISigma 1 M Z)
    (hA : OracleDeltaOneSet Z A) : Rand Y A := by
  intro e he
  obtain ⟨e', heq⟩ := exists_same_certificates hI hA e
  have he' : Test e' Z := by
    intro i K c W d k hlist hd hc
    apply he i K c W d k hlist hd
    intro h hh
    exact (heq i (seqAt K c h) (seqAt W d h)).mp (hc h hh)
  obtain ⟨i, hi⟩ := hr e' he'
  refine ⟨i, fun h ↦ ?_⟩
  obtain ⟨σ, w, hσ, hc⟩ := h
  exact hi ⟨σ, w, hσ, (heq i σ w).mpr hc⟩

end Pigeonhole_Principle.Randomness
