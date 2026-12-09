module

public import Pigeonhole_Principle.CertifiedTableDefinitions
public import Pigeonhole_Principle.HalfConcentration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def TableRemaining (a A W T H : M) : Prop :=
  H < exp2 a ∧ ∀ x < a, bitM H x = 1 ↔
    bitM A x = 1 ∧ ¬ ∃ z < W, bitM T (mPair x z) = 1

def TableRowConcentration {p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3)) (k : ℕ)
    (v : Fin p → M) (a A K c L d : M) : Prop :=
  ∃ W T C H J e : M, CertifiedTable ρ α v a A W T C ∧
    TableRemaining a A W T H ∧ CodedRowSum a H K c J e ∧
      (k : M) * seqAt J e a < seqAt L d a

def TableRowHalfConcentrated {p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (v : Fin p → M) (a A : M) : Prop :=
  ∀ K c : M, c < exp2 (K * a) → ∀ L d : M,
    CodedRowSum a A K c L d → 0 < seqAt L d a →
      TableRowConcentration ρ α 2 v a A K c L d

end Pigeonhole_Principle
