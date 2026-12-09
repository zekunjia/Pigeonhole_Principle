module

public import Pigeonhole_Principle.OracleCertificateCompiler
public import Pigeonhole_Principle.OracleHigherClosure

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M : Type u} [ExpArith M] {Z : Set M}

theorem OraclePiDefinable.exists_certificateProgram
    (hI : ModelsOracleISigma 1 M Z) {P : (Fin 3 → M) → Prop}
    (hP : OraclePiDefinable 1 Z P) :
    ∃ e : M, ∀ i σ w : M, Randomness.Cert e Z i σ w ↔ P ![i, σ, w] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨p, params, φ, hφ, heq⟩ := hP
  obtain ⟨B, hB, hBiff⟩ := exists_single_all_of_isPi1 hI0 hφ
  obtain ⟨C, hC⟩ := OracleProgram.exists_certificateCompiler.{u} B hB
  refine ⟨C.eval params, fun i σ w ↦ ?_⟩
  refine (hC Z hI params i σ w).trans ?_
  have hnorm := hBiff (Fin.append params ![i, σ, w]) ![Z]
  have hv (s : M) : Fin.snoc (Fin.append params ![i, σ, w]) s =
      Fin.append params ![i, σ, w, s] := by
    rw [← Fin.append_snoc]
    congr 1
    simp only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
  simpa only [hv] using hnorm.symm.trans (heq ![i, σ, w])

end Pigeonhole_Principle
