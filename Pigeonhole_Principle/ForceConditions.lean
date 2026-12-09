module

public import Pigeonhole_Principle.OracleConcentration

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
variable {M : Type*} [ExpArith M]

structure ForceCondition (Z : Set M) where
  T : M → Prop
  tree : IsTree T
  definable : OracleSigmaDefinable 1 Z (fun w : Fin 1 → M ↦ T (w 0))
  l : M
  x : M
  valid : x < exp2 l
  d : ℕ
  dense : Dense T l x d

namespace ForceCondition
variable {Z : Set M}

def Stronger (a b : ForceCondition Z) : Prop :=
  Prefix (BinaryString.mk b.l b.x) (BinaryString.mk a.l a.x) ∧ ∀ s, a.T s → b.T s

end ForceCondition
end Pigeonhole_Principle.HalfMeasureTrees
