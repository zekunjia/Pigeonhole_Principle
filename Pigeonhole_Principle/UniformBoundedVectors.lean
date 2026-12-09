module

public import Pigeonhole_Principle.UniformBoundedRecursion

@[expose] public section

namespace Pigeonhole_Principle.UniformBoundedFunction

universe u

variable {M : Type u} [ExpArith M] {r q : ℕ}

theorem eval_vecCons (F : UniformBoundedFunction.{u} r)
    (G : Fin q → UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (fun i ↦ (Matrix.vecCons F G i).eval v) =
      Matrix.vecCons (F.eval v) (fun i ↦ (G i).eval v) := by
  ext i
  cases i using Fin.cases <;> simp

theorem eval_vecEmpty (v : Fin r → M) :
    (fun i ↦ ((![] : Fin 0 → UniformBoundedFunction.{u} r) i).eval v) = ![] := by
  ext i
  exact i.elim0

theorem eval_snoc (F : Fin q → UniformBoundedFunction.{u} r)
    (G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (fun i ↦ ((Fin.snoc F G : Fin (q + 1) → UniformBoundedFunction.{u} r) i).eval v) = Fin.snoc (fun i ↦ (F i).eval v) (G.eval v) := by
  ext i
  cases i using Fin.lastCases <;> simp

end Pigeonhole_Principle.UniformBoundedFunction
