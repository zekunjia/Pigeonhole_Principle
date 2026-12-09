module

public import Pigeonhole_Principle.OracleCounterRoutines

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

variable {r : ℕ} {M : Type*}

def PreservesBelow (b : ℕ) (v w : Fin r → M) : Prop :=
  ∀ i, i.val < b → w i = v i

namespace PreservesBelow

@[refl] theorem refl (b : ℕ) (v : Fin r → M) : PreservesBelow b v v := fun _ _ ↦ rfl

theorem trans {b : ℕ} {u v w : Fin r → M}
    (h : PreservesBelow b u v) (h' : PreservesBelow b v w) : PreservesBelow b u w :=
  fun i hi ↦ (h' i hi).trans (h i hi)

theorem mono {a b : ℕ} {v w : Fin r → M} (h : PreservesBelow b v w) (hab : a ≤ b) :
    PreservesBelow a v w := fun i hi ↦ h i (hi.trans_le hab)

theorem update (b : ℕ) (v : Fin r → M) (i : Fin r) (x : M) (hi : b ≤ i.val) :
    PreservesBelow b v (Function.update v i x) := by
  intro j hj
  have hji : j ≠ i := by intro h; subst j; omega
  exact Function.update_of_ne hji _ _

theorem assignment {b m : ℕ} {v w : Fin r → M} (h : PreservesBelow b v w)
    (V : Fin m → Fin r) (hV : ∀ i, (V i).val < b) :
    (fun i ↦ w (V i)) = (fun i ↦ v (V i)) := funext fun i ↦ h (V i) (hV i)

end PreservesBelow

namespace Routine

variable [ExpArith M]

def ComputesAt (Z : Set M) (R : Routine r) (b : Fin r) (v : Fin r → M) (y : M) : Prop :=
  ∃ w : Fin r → M, Runs Z R v w ∧ w b = y ∧ PreservesBelow b.val v w

end Routine

end Pigeonhole_Principle.OracleCounter
