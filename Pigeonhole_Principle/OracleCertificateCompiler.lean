module

public import Pigeonhole_Principle.OracleBoundedDeciders
public import Pigeonhole_Principle.CertificatePredicates
public import Pigeonhole_Principle.UniformBoundedPrimitiveRecursive

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace OracleProgram

theorem packInputs_four {M : Type*} [ExpArith M] (i σ w s : M) :
    packInputs ![i, σ, w, s] = Certificate.input i σ w s := rfl

theorem exists_certificateCompiler {p : ℕ} (B : OracleFormula (p + 4)) (hB : B.IsSigma0) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M) (i σ w : M),
        Certificate.Holds rejectionFormula.{u} Z (C.eval params) i σ w ↔
          ∀ s : M, OracleHolds B (Fin.append params ![i, σ, w, s]) Z := by
  obtain ⟨C, hC⟩ := exists_bounded_decider B hB
  refine ⟨C, ?_⟩
  intro M _ Z hI params i σ w
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  rw [Certificate.holds_iff_no_rejection hI0]
  constructor
  · intro hc s
    by_contra hn
    have hzero : Computes Z (C.eval params) (Certificate.input i σ w s) 0 := by
      simpa only [packInputs_four, (truthValue_eq_zero (M := M) _).mpr hn] using
        hC Z hI params ![i, σ, w, s]
    obtain ⟨t, ht⟩ := (computes_zero_iff_rejection hI0 Z _ _).mp hzero
    exact hc s t ht
  · intro hB s t ht
    have hone : Computes Z (C.eval params) (Certificate.input i σ w s) 1 := by
      simpa only [packInputs_four, (truthValue_eq_one (M := M) _).mpr (hB s)] using
        hC Z hI params ![i, σ, w, s]
    have hzero := (computes_zero_iff_rejection hI0 Z _ _).mpr ⟨t, ht⟩
    exact zero_ne_one (hzero.deterministic hI0 hone)

theorem exists_primitiveRecursive_certificateCompiler {p : ℕ}
    (B : OracleFormula (p + 4)) (hB : B.IsSigma0) :
    ∃ C : UniformBoundedFunction.{0} p, Primrec (C.eval (M := ℕ)) ∧
      ∀ {M : Type} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M) (i σ w : M),
        Certificate.Holds rejectionFormula.{0} Z (C.eval params) i σ w ↔
          ∀ s : M, OracleHolds B (Fin.append params ![i, σ, w, s]) Z := by
  obtain ⟨C, hC⟩ := exists_certificateCompiler.{0} B hB
  exact ⟨C, C.primrec_eval, hC⟩

end OracleProgram

namespace Randomness

variable {M : Type u} [ExpArith M]

def Cert (e : M) (Z : Set M) (i σ w : M) : Prop :=
  Certificate.Holds OracleProgram.rejectionFormula.{u} Z e i σ w

def Component (e : M) (Z : Set M) (i : M) (Y : Set M) : Prop :=
  Certificate.Component OracleProgram.rejectionFormula.{u} Z e i Y

def Test (e : M) (Z : Set M) : Prop :=
  Certificate.Test OracleProgram.rejectionFormula.{u} Z e

def Rand (Y Z : Set M) : Prop :=
  Certificate.Random OracleProgram.rejectionFormula.{u} Y Z

theorem cert_pi1 (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OraclePiDefinable 1 Z (fun v : Fin 4 → M ↦ Cert (v 0) Z (v 1) (v 2) (v 3)) :=
  Certificate.holds_pi1 hI0 _ OracleProgram.rejectionFormula_delta0 Z

end Randomness

end Pigeonhole_Principle
