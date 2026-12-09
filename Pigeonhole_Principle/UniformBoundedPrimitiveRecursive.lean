module

public import Pigeonhole_Principle.UniformBoundedFunctions
public import Pigeonhole_Principle.BoundedFormulaComputability

@[expose] public section

namespace Pigeonhole_Principle

theorem UniformBoundedFunction.primrec_eval {r : ℕ} (F : UniformBoundedFunction.{0} r) :
    Primrec (F.eval (M := ℕ)) := by
  have hI0 : ModelsISigma 0 ℕ ∅ := modelsISigma_nat 0 ∅
  apply Primrec.of_graph
  · exact ⟨fun v ↦ F.bound.eval v, primrec_term_eval F.bound, fun v ↦ (F.lt_bound hI0 v).le⟩
  · have hgraph : PrimrecRel (fun v : Fin r → ℕ ↦ fun y : ℕ ↦
        FOHolds F.graph (Fin.snoc v y)) :=
      (primrec_bounded_foHolds F.graph_delta0).comp (primrec_fin_snoc r)
    exact hgraph.of_eq (fun v y ↦ F.graph_iff hI0 v y)

end Pigeonhole_Principle
