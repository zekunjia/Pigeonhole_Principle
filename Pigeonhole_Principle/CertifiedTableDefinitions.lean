module

public import Pigeonhole_Principle.WitnessSystemCoding
public import Pigeonhole_Principle.DefinablePairColoring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def tableBound (a W : M) : M := pairIndexBound (a + W)

theorem mPair_lt_tableBound (hI0 : ModelsISigma 0 M ∅)
    {a W x z : M} (hx : x < a) (hz : z < W) :
    mPair x z < tableBound a W := by
  exact mPair_lt_pairIndexBound hI0
    (hx.le.trans (le_add_of_nonneg_right zero_le))
    (hz.le.trans (le_add_of_nonneg_left zero_le))

def TableSupport (a A W T : M) : Prop :=
  T < exp2 (tableBound a W) ∧
    ∀ q < tableBound a W, bitM T q = 1 →
      ∃ x < a, ∃ z < W, bitM A x = 1 ∧ mPair x z = q

def CertifiedTable {p : ℕ} (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (v : Fin p → M) (a A W T C : M) : Prop :=
  TableSupport a A W T ∧
    ∀ x < a, bitM A x = 1 → ∀ z < W,
      (bitM T (mPair x z) = 1 → FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ∧
      (bitM T (mPair x z) ≠ 1 →
        ∃ t < C, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t))

def ExactWitnessTable {p : ℕ} (ρ : FOFormula (p + 2))
    (v : Fin p → M) (a A W T : M) : Prop :=
  TableSupport a A W T ∧
    ∀ x < a, bitM A x = 1 → ∀ z < W,
      bitM T (mPair x z) = 1 ↔ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)

def TableDomain (a W T D : M) : Prop :=
  D < exp2 a ∧ ∀ x < a,
    bitM D x = 1 ↔ ∃ z < W, bitM T (mPair x z) = 1

namespace WitnessSystem

variable {n : ℕ}

def IsCertifiedTable (S : WitnessSystem n M) (α : FOFormula (S.parameters + 3))
    (W T C : M) : Prop :=
  CertifiedTable S.formula α S.values S.bound S.code W T C

def IsExactTable (S : WitnessSystem n M) (W T : M) : Prop :=
  ExactWitnessTable S.formula S.values S.bound S.code W T

end WitnessSystem

end Pigeonhole_Principle
