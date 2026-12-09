module

public import Pigeonhole_Principle.PartitionSystems
public import Pigeonhole_Principle.RefiningPartitionOrder

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace PartitionSystem

variable {n : ℕ} {M : Type*} [ExpArith M]
variable (P : PartitionSystem n M)

noncomputable def orderData (hI : ModelsFirstOrderISigma n M) (hT : P.Total) :
    RefiningPartitionOrder M M where
  domain x := x < P.size
  equiv := P.Cutoff
  equiv_refl := fun B {_} _ ↦ P.cutoff_refl B _
  equiv_symm := fun B {_ _} _ _ ↦ P.cutoff_symm B
  equiv_trans := P.cutoff_trans
  split := P.split hI
  split_symm := fun {_ _} _ _ ↦ P.split_symm hI _ _
  equiv_iff_lt_split := P.cutoff_iff_lt_split hI hT
  repr := P.classMin hI
  repr_eq_iff := P.classMin_eq_iff hI

def Compare (hI : ModelsFirstOrderISigma n M) (x y : M) : Prop :=
  x ≠ y ∧ P.classMin hI (P.split hI x y) x < P.classMin hI (P.split hI x y) y

theorem compare_irrefl (hI : ModelsFirstOrderISigma n M) (x : M) :
    ¬ P.Compare hI x x := fun h ↦ h.1 rfl

theorem compare_asymm (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y : M} (hx : x < P.size) (hy : y < P.size)
    (hxy : P.Compare hI x y) : ¬ P.Compare hI y x :=
  (P.orderData hI hT).compare_asymm hx hy hxy

theorem compare_trichotomy (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y : M} (hx : x < P.size) (hy : y < P.size) :
    P.Compare hI x y ∨ x = y ∨ P.Compare hI y x :=
  (P.orderData hI hT).compare_trichotomy hx hy

theorem compare_of_ne (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y : M} (hx : x < P.size) (hy : y < P.size) (hne : x ≠ y) :
    P.Compare hI x y ∨ P.Compare hI y x :=
  (P.orderData hI hT).compare_of_ne hx hy hne

theorem compare_trans (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {x y z : M} (hx : x < P.size) (hy : y < P.size) (hz : z < P.size)
    (hxy : P.Compare hI x y) (hyz : P.Compare hI y z) : P.Compare hI x z :=
  (P.orderData hI hT).compare_trans hx hy hz hxy hyz

theorem cutoff_convex (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) {x y z : M} (hx : x < P.size) (hy : y < P.size) (hz : z < P.size)
    (hxy : P.Compare hI x y) (hyz : P.Compare hI y z) (hxz : P.Cutoff B x z) :
    P.Cutoff B x y ∧ P.Cutoff B y z :=
  (P.orderData hI hT).equiv_convex B hx hy hz hxy hyz hxz

theorem compare_of_cutoff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) {x y x' y' : M}
    (hx : x < P.size) (hy : y < P.size) (hx' : x' < P.size) (hy' : y' < P.size)
    (hxy : P.Compare hI x y) (hsep : ¬ P.Cutoff B x y)
    (hxx' : P.Cutoff B x' x) (hyy' : P.Cutoff B y' y) : P.Compare hI x' y' :=
  (P.orderData hI hT).compare_of_equiv B hx hy hx' hy' hxy hsep hxx' hyy'

theorem compare_strictTotalOrder (hI : ModelsFirstOrderISigma n M) (hT : P.Total) :
    IsStrictTotalOrder {x : M // x < P.size} (fun x y ↦ P.Compare hI x.val y.val) :=
  (P.orderData hI hT).compare_strictTotalOrder

theorem split_eq_of_least (hI : ModelsFirstOrderISigma n M) {x y z : M}
    (hz : IsLeastRelWitness P.system.Rel (unorderedPair x y) z) :
    P.split hI x y = z + 1 := by
  have hle := leastRelWitness_le hI P.system.pi_relation hz.1
  have hspec := leastRelWitness_spec hI P.system.pi_relation ⟨z, hz.1⟩
  have hge : z ≤ leastRelWitness hI P.system.pi_relation (unorderedPair x y) :=
    le_of_not_gt (fun hlt ↦ hz.2 _ hlt hspec.1)
  simp only [split, le_antisymm hle hge]

end PartitionSystem

end Pigeonhole_Principle
