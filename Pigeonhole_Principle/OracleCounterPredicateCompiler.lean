module

public import Pigeonhole_Principle.OracleCounterFormulaCompiler
public import Pigeonhole_Principle.UniformOraclePredicates

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

universe u

open ExpArith

theorem exists_predicateRoutine {m : ℕ} (P : UniformOraclePredicate.{u} m) :
    ∃ (s : ℕ) (hs : 0 < s),
      ∀ (r b : ℕ) (hr : b + s ≤ r) (V : Fin m → Fin r),
        (∀ i, (V i).val < b) → ∃ R : Routine r,
          ∀ {M : Type u} [ExpArith M] (Z : Set M), ModelsOracleISigma 1 M Z →
            ∀ v : Fin r → M, ComputesAt Z R ⟨b, by omega⟩ v
              (OracleProgram.truthValue (P.eval Z (fun i ↦ v (V i)))) := by
  obtain ⟨s, hs, h⟩ := exists_formulaRoutine.{u} P.formula P.delta0
  refine ⟨s, hs, ?_⟩
  intro r b hr V hV
  obtain ⟨R, hR⟩ := h r b hr V hV
  refine ⟨R, ?_⟩
  intro M _ Z hI v
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hZ : (fun _ : Fin 1 ↦ Z) = ![Z] := by
    funext i
    fin_cases i
    rfl
  have hsem : P.formula.Holds (fun i ↦ v (V i)) (fun _ ↦ Z) =
      P.eval Z (fun i ↦ v (V i)) := by
    rw [hZ]
    exact propext (P.holds_iff hI0 Z _)
  simpa only [hsem] using hR Z hI v

end Pigeonhole_Principle.OracleCounter.Routine
