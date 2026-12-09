module

public import Pigeonhole_Principle.Arithmetic
public import PaperLib.Logic.ReverseMathematics.WeakArithmeticCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace ComparisonFormula

variable {M : Type*} [ExpArith M] {p : ℕ}

def RawCutoff (ρ : FOFormula (p + 2)) (v : Fin p → M) (B x y : M) : Prop :=
  x = y ∨ ¬ ∃ z < B,
    FOHolds ρ (Fin.snoc (Fin.snoc v (mPair (min x y) (max x y))) z)

def RawLambda (ρ : FOFormula (p + 2)) (v : Fin p → M) (s x y B : M) : Prop :=
  ∃ a < s, RawCutoff ρ v B a x ∧
    ∀ b < s, RawCutoff ρ v B b y → a < b

def RawColor (ρ : FOFormula (p + 2)) (v : Fin p → M) (s x y i : M) : Prop :=
  x < y ∧ y < s ∧ ∃ z : M,
    FOHolds ρ (Fin.snoc (Fin.snoc v (mPair x y)) z) ∧
    (∀ w < z, ¬ FOHolds ρ (Fin.snoc (Fin.snoc v (mPair x y)) w)) ∧
    ((i = 0 ∧ RawLambda ρ v s x y (z + 1)) ∨
      (i = 1 ∧ RawLambda ρ v s y x (z + 1)))

end ComparisonFormula

end Pigeonhole_Principle
