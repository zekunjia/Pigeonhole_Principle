module

public import Pigeonhole_Principle.Arithmetic
public import Pigeonhole_Principle.CodedSetOperations

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

/-- A Πₙ relation with number parameters on a coded finite domain. Totality means that each
element has a witness. -/
structure WitnessSystem (n : ℕ) (M : Type*) [ExpArith M] where
  parameters : ℕ
  formula : FOFormula (parameters + 2)
  isPi : formula.IsPi n
  values : Fin parameters → M
  bound : M
  code : M
  code_lt : code < exp2 bound

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

def Rel (S : WitnessSystem n M) (x z : M) : Prop :=
  FOHolds S.formula (Fin.snoc (Fin.snoc S.values x) z)

def Mem (S : WitnessSystem n M) (x : M) : Prop :=
  x < S.bound ∧ bitM S.code x = 1

def Total (S : WitnessSystem n M) : Prop :=
  ∀ x : M, S.Mem x → ∃ z : M, S.Rel x z

def IsStage (S : WitnessSystem n M) (W D : M) : Prop :=
  D < exp2 S.bound ∧ ∀ x < S.bound,
    bitM D x = 1 ↔ bitM S.code x = 1 ∧ ∃ z < W, S.Rel x z

def IsRemaining (S : WitnessSystem n M) (W E : M) : Prop :=
  E < exp2 S.bound ∧ ∀ x < S.bound,
    bitM E x = 1 ↔ bitM S.code x = 1 ∧ ¬ ∃ z < W, S.Rel x z

def UnitHalf (S : WitnessSystem n M) : Prop :=
  ∃ W E : M, S.IsRemaining W E ∧
    2 * cardMask S.bound E < cardMask S.bound S.code

end WitnessSystem

def AllTotalUnitHalf (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ S : WitnessSystem n M, S.Total →
    0 < ExpArith.cardMask S.bound S.code → S.UnitHalf

def FormulaInjection {M : Type*} [ExpArith M] {p : ℕ}
    (θ : FOFormula (p + 2)) (v : Fin p → M) (a b : M) : Prop :=
  (∀ x < a, ∃ y < b, FOHolds θ (Fin.snoc (Fin.snoc v x) y)) ∧
    ∀ x < a, ∀ x' < a, ∀ y < b, ∀ y' < b,
      FOHolds θ (Fin.snoc (Fin.snoc v x) y) →
      FOHolds θ (Fin.snoc (Fin.snoc v x') y') → (x = x' ↔ y = y')

/-- The weak pigeonhole scheme excludes Σₙ-definable injections from [0, 2b) into [0, b) for
positive b. -/
def ModelsWPHP (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + 2)), θ.IsSigma n →
    ∀ v : Fin p → M, ∀ h : M, 0 < h → ¬ FormulaInjection θ v (2 * h) h

end Pigeonhole_Principle
