module

public import Pigeonhole_Principle.UniformBoundedMinimum

@[expose] public section

namespace Pigeonhole_Principle.UniformBoundedFunction

universe u

noncomputable def ite {r : ℕ} (P : UniformBoundedPredicate.{u} r)
    (F G : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r := by
  classical
  refine {
    eval := fun v ↦ if P.eval v then F.eval v else G.eval v
    graph := .or (.and P.formula.liftVar F.graph) (.and P.formula.not.liftVar G.graph)
    graph_delta0 := .or (.and P.delta0.liftVar F.graph_delta0)
      (.and P.delta0.not.liftVar G.graph_delta0)
    bound := .add F.bound G.bound
    graph_iff := ?_
    lt_bound := ?_ }
  · intro M _ hI0 v y
    simp only [FOHolds, L2Formula.holds_or, L2Formula.holds_and,
      L2Formula.holds_liftVar, L2Formula.holds_not]
    change (FOHolds P.formula v ∧ FOHolds F.graph (Fin.snoc v y)) ∨
      (¬FOHolds P.formula v ∧ FOHolds G.graph (Fin.snoc v y)) ↔ _
    rw [P.holds_iff hI0, F.graph_iff hI0, G.graph_iff hI0]
    split_ifs <;> simp_all
  · intro M _ hI0 v
    change (if P.eval v then F.eval v else G.eval v) < F.bound.eval v + G.bound.eval v
    split_ifs
    · exact lt_of_lt_of_le (F.lt_bound hI0 v) le_self_add
    · exact lt_of_lt_of_le (G.lt_bound hI0 v) le_add_self

@[simp] theorem eval_ite {M : Type u} [ExpArith M] {r : ℕ}
    (P : UniformBoundedPredicate.{u} r) (F G : UniformBoundedFunction.{u} r)
    (v : Fin r → M) [Decidable (P.eval v)] :
    (ite P F G).eval v = if P.eval v then F.eval v else G.eval v := by
  classical
  by_cases h : P.eval v <;> simp [ite, h]

end Pigeonhole_Principle.UniformBoundedFunction
