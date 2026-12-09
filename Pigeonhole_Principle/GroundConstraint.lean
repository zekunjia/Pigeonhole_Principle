module

public import Pigeonhole_Principle.GroundUniversality
public import Pigeonhole_Principle.GroundLocalCheck
public import Pigeonhole_Principle.StaticConstraints
public import Pigeonhole_Principle.GroundFixed

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch

universe u
variable {M : Type u} [ExpArith M]

noncomputable def constraint (δ : FOFormula 2) : Constraint.{u} :=
  (UniformOraclePredicate.arithmetic (Ground.Static.check.comp ![.var 3,.var 4])).and
    ((UniformOraclePredicate.arithmetic (GroundAux.check.comp ![.var 2,.var 3,.var 4])).and
      (GroundFixed.check δ))

theorem constraint_iff (δ : FOFormula 2) (Z : Set M) (e list k b a : M) :
    (constraint δ).eval Z ![e,list,k,b,a] ↔ Ground.Static.check.eval ![b,a] ∧
      GroundAux.check.eval ![k,b,a] ∧ (GroundFixed.check δ).eval Z ![e,list,k,b,a] := by
  let v := ![e,list,k,b,a]
  have v₂ : (fun i => ((![.var 3,.var 4] : Fin 2 → UniformBoundedFunction.{u} 5) i).eval v) =
      ![b,a] := by ext i; fin_cases i <;> rfl
  have v₃ : (fun i => ((![.var 2,.var 3,.var 4] : Fin 3 → UniformBoundedFunction.{u} 5) i).eval v) =
      ![k,b,a] := by ext i; fin_cases i <;> rfl
  simp only [constraint,UniformOraclePredicate.eval_and,UniformOraclePredicate.eval_arithmetic,
    UniformBoundedPredicate.eval_comp]
  exact and_congr ((congrArg Ground.Static.check.eval v₂).to_iff)
    (and_congr_left (fun _ => (congrArg GroundAux.check.eval v₃).to_iff))

end Pigeonhole_Principle.UniversalSequence.GroundSearch
