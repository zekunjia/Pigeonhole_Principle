module

public import Pigeonhole_Principle.StandardProgramIndex

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.OrderedMachine
open ExpArith
universe u

noncomputable def traceTest (r e : ℕ) : UniformOraclePredicate.{u} 3 :=
  (OracleMultitape.haltingPredicate r).comp ![.const e,.var 0,.var 1,.var 2]

noncomputable def computesFormula (r e : ℕ) : FOFormula 2 :=
  (HalfMeasureTrees.insertPred (fun _ : Fin 1 ↦ signedJumpFormula.{u}) (traceTest.{u} r e).formula
    Fin.elim0 id).ex

theorem holds_computesFormula {M : Type u} [ExpArith M] (h0 : ModelsISigma 0 M ∅)
    (r e : ℕ) (i y : M) :
    FOHolds (computesFormula.{u} r e) ![i,y] ↔
      OracleMultitape.Computes r (haltingOracle M) (e:M) i y := by
  rw [computesFormula,FOHolds,L2Formula.holds_ex,OracleMultitape.Computes]
  apply exists_congr
  intro w
  rw [HalfMeasureTrees.holds_insertPred]
  have oracle : (fun (_ : Fin 1) ↦ {x | signedJumpFormula.{u}.Holds
      (Fin.snoc ((Fin.snoc ![i,y] w) ∘ Fin.elim0) x) (emptySetAssignment M)}) =
      ![haltingOracle M] := by
    funext j
    fin_cases j
    ext x
    change FOHolds signedJumpFormula _ ↔ FOHolds signedJumpFormula ![x]
    apply iff_of_eq; apply congrArg (fun z : Fin 1 → M ↦ FOHolds signedJumpFormula.{u} z)
    ext a; fin_cases a; rfl
  rw [oracle]
  change OracleHolds (traceTest r e).formula (Fin.snoc ![i,y] w) (haltingOracle M) ↔ _
  rw [(traceTest r e).holds_iff h0,traceTest,UniformOraclePredicate.eval_comp,
    OracleMultitape.eval_haltingPredicate h0]
  simp [UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_var]

end Pigeonhole_Principle.UniversalSequence.OrderedMachine
