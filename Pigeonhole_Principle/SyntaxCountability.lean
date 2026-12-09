module

public import Pigeonhole_Principle.WitnessSystems
public import Mathlib.Tactic.DeriveCountable

@[expose] public section

deriving instance Countable for L2Term
deriving instance Countable for L2Formula

namespace Pigeonhole_Principle

instance witnessSystem_countable (n : ℕ) (M : Type*) [ExpArith M] [Countable M] :
    Countable (WitnessSystem n M) := by
  let f : WitnessSystem n M → Σ p : ℕ, FOFormula (p + 2) × (Fin p → M) × M × M :=
    fun S ↦ ⟨S.parameters, S.formula, S.values, S.bound, S.code⟩
  refine Function.Injective.countable (f := f) ?_
  intro S T h
  cases S
  cases T
  cases h
  rfl

end Pigeonhole_Principle
