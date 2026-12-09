module

public import Pigeonhole_Principle.InternalSumsWeights

@[expose] public section

namespace Pigeonhole_Principle.BinaryCut

open ExpArith

variable {M : Type*} [ExpArith M]

theorem internal_sum_lt_of_first (hI0 : ModelsISigma 0 M ∅)
    {B : M} (hB : 0 < B) {f g F G : M → M}
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hs : IsInternalSum B f F) (ht : IsInternalSum B g G)
    (hle : ∀ x < B, f x ≤ g x) (hfirst : f 0 < g 0) : F B < G B := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ B → v 0 = 0 ∨ F (v 0) < G (v 0)) :=
    ((Delta0Function.var 0).le (.const B)).imp
      (((Delta0Function.var 0).eq (.const 0)).or (hF.lt hG))
  have hz : (0 : M) ≤ B → (0 : M) = 0 ∨ F 0 < G 0 := fun _ ↦ Or.inl rfl
  have hstep (x : M) (hx : x ≤ B → x = 0 ∨ F x < G x)
      (hxB : x + 1 ≤ B) : x + 1 = 0 ∨ F (x + 1) < G (x + 1) := by
    have hlt : x < B := add_one_le_iff.mp hxB
    right
    rw [hs.2 x hlt, ht.2 x hlt]
    rcases hx hlt.le with hzero | hstrict
    · subst x
      simpa only [hs.1, ht.1, zero_add] using hfirst
    · exact add_lt_add_of_lt_of_le hstrict (hle x hlt)
  exact (hd.induction hI0 hz hstep B le_rfl).resolve_left (ne_of_gt hB)

end Pigeonhole_Principle.BinaryCut
