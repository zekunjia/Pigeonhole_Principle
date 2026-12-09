module

public import Pigeonhole_Principle.BinaryStringPrefixes
public import Pigeonhole_Principle.UnpairDefinability
public import Pigeonhole_Principle.InternalSums

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

theorem length_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 1 → M ↦ length (v 0)) :=
  .unpairLeft hI0 (.var 0)

theorem value_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 1 → M ↦ value (v 0)) :=
  .unpairRight hI0 (.var 0)

theorem mk_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ mk (v 0) (v 1)) :=
  .pair hI0 (.var 0) (.var 1)

theorem bit_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ bit (v 0) (v 1)) :=
  .bit hI0 (.unpairRight hI0 (.var 0))
    ((Delta0Function.unpairLeft hI0 (.var 0)).subM ((Delta0Function.var 1).add (.const 1)))

theorem valid_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 1 → M ↦ Valid (v 0)) :=
  (value_definable hI0).lt (length_definable hI0).exp2

theorem prefix_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 2 → M ↦ Prefix (v 0) (v 1)) := by
  have hlen : Delta0Definable (fun v : Fin 2 → M ↦ length (v 0) ≤ length (v 1)) :=
    ((length_definable hI0).reindex (fun _ ↦ 0)).le
      ((length_definable hI0).reindex (fun _ ↦ 1))
  have hbody : Delta0Definable (fun v : Fin 3 → M ↦
      v 2 < length (v 0) → bit (v 0) (v 2) = bit (v 1) (v 2)) :=
    ((Delta0Function.var 2).lt (.unpairLeft hI0 (.var 0))).imp
      (((bit_definable hI0).binary_comp (.var 0) (.var 2)).eq
        ((bit_definable hI0).binary_comp (.var 1) (.var 2)))
  have hall := hbody.bounded_all ((TermDefinable.var 0).add (.const 1))
  have heq : Delta0Definable (fun v : Fin 2 → M ↦
      ∀ x < length (v 0), bit (v 0) x = bit (v 1) x) := by
    apply hall.congr
    intro v
    change (∀ x < v 0 + 1, x < length (v 0) → bit (v 0) x = bit (v 1) x) ↔ _
    constructor
    · exact fun h x hx ↦ h x
        (lt_trans hx (lt_of_le_of_lt (mUnpair1_le hI0 _) (ExpArith.lt_add_one _))) hx
    · exact fun h x _ hx ↦ h x hx
  exact ((valid_definable hI0).reindex (fun _ ↦ 0)).and
    (((valid_definable hI0).reindex (fun _ ↦ 1)).and (hlen.and heq))

end Pigeonhole_Principle.BinaryString
