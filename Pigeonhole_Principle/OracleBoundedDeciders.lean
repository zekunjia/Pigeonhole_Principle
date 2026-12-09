module

public import Pigeonhole_Principle.OracleBoundedFormulaCompiler

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

noncomputable def packInputs {M : Type*} [ExpArith M] : {q : ℕ} → (Fin q → M) → M
  | 0, _ => 0
  | 1, v => v 0
  | n + 2, v => mPair (v 0) (packInputs (fun j : Fin (n + 1) ↦ v j.succ))

noncomputable def inputVariables (r : ℕ) : (q : ℕ) → Fin q → UniformBoundedFunction.{u} r
  | 0 => Fin.elim0
  | 1 => fun _ ↦ inputProgram
  | n + 2 => Fin.cons headProgram (fun j ↦ shiftProgram (inputVariables r (n + 1) j))

noncomputable def parameterVariables (p q : ℕ) : Fin (p + q) → UniformBoundedFunction.{u} p :=
  Fin.addCases (fun j ↦ literalCode (.var j)) (inputVariables p q)

theorem inputVariables_correct {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) {r : ℕ} (params : Fin r → M) (q : ℕ) (v : Fin q → M) :
    ∀ i, Computes Z (((inputVariables r q) i).eval params) (packInputs v) (v i) := by
  induction q with
  | zero => exact fun i ↦ i.elim0
  | succ q ih =>
    cases q with
    | zero =>
      intro i
      fin_cases i
      change Computes Z (inputProgram.eval params) (v 0) (v 0)
      rw [eval_inputProgram]
      exact computes_input hI0 Z (v 0)
    | succ n =>
      intro i
      cases i using Fin.cases with
      | zero =>
        simpa only [inputVariables, Fin.cons_zero, packInputs] using
          computes_headProgram hI0 Z params (v 0) (packInputs (fun j : Fin (n + 1) ↦ v j.succ))
      | succ j =>
        have hv := ih (v := fun j : Fin (n + 1) ↦ v j.succ) j
        simpa only [inputVariables, Fin.cons_succ, packInputs] using
          computes_shiftProgram hI0 _ params hv (v 0)

theorem parameterVariables_correct {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) {p q : ℕ} (params : Fin p → M) (v : Fin q → M) :
    ∀ i, Computes Z (((parameterVariables p q) i).eval params)
      (packInputs v) (Fin.append params v i) := by
  intro i
  exact Fin.addCases (fun j ↦ by
    simpa only [parameterVariables, Fin.addCases_left, Fin.append_left, eval_literalCode,
      UniformBoundedFunction.eval_var] using computes_literal hI0 Z (params j) (packInputs v))
    (fun j ↦ by
      simpa only [parameterVariables, Fin.addCases_right, Fin.append_right] using
        inputVariables_correct hI0 Z params q v j) i

theorem exists_bounded_decider {p q : ℕ} (φ : OracleFormula (p + q)) (hφ : φ.IsSigma0) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M) (v : Fin q → M),
        Computes Z (C.eval params) (packInputs v) (truthValue (OracleHolds φ (Fin.append params v) Z)) := by
  obtain ⟨C, hC⟩ := exists_boundedFormulaProgram φ hφ (parameterVariables p q)
  refine ⟨C, ?_⟩
  intro M _ Z hI params v
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hZ : (fun _ : Fin 1 ↦ Z) = ![Z] := by funext j; fin_cases j; rfl
  simpa only [OracleHolds, hZ] using
    hC Z hI params (packInputs v) (Fin.append params v) (parameterVariables_correct hI0 Z params v)

end Pigeonhole_Principle.OracleProgram
