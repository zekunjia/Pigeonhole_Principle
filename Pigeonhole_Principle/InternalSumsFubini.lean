module

public import Pigeonhole_Principle.InternalSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem internal_sum_fubini (hI0 : ModelsISigma 0 M ∅)
    {B D : M} {f : (Fin 2 → M) → M}
    (R : InternalSumFamily B f)
    (C : InternalSumFamily D (fun v : Fin 2 → M ↦ f ![v 1, v 0]))
    {F G : M → M}
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hsF : IsInternalSum D (fun i ↦ R.sum ![i, B]) F)
    (hsG : IsInternalSum B (fun x ↦ C.sum ![x, D]) G) : F D = G B := by
  have hswap : Delta0Function (fun v : Fin 2 → M ↦ R.sum ![v 1, v 0]) :=
    R.definable.binary_comp (.var 1) (.var 0)
  let T := InternalSumFamily.ofBound hI0 hswap D (R.bound + 1)
    (fun v i _ ↦ lt_of_le_of_lt (R.le_bound ![i, v 0])
      (lt_trans (ExpArith.lt_add_one R.bound) (ExpArith.lt_exp2 (R.bound + 1))))
  have hT (x : M) : IsInternalSum D (fun i ↦ R.sum ![i, x]) (fun i ↦ T.sum ![x, i]) :=
    T.spec_binary x
  have hC (x : M) : IsInternalSum D (fun i ↦ f ![i, x]) (fun i ↦ C.sum ![x, i]) :=
    C.spec_binary x
  have htzero : T.sum ![0, D] = 0 :=
    IsInternalSum.congr hI0 (T.definable.binary_comp (.const 0) (.var 0))
      (Delta0Function.const 0) (hT 0) (IsInternalSum.zero D)
      (fun i _ ↦ (R.spec_binary i).1) D le_rfl
  have htstep (x : M) (hx : x < B) :
      T.sum ![x + 1, D] = T.sum ![x, D] + C.sum ![x, D] := by
    exact IsInternalSum.congr hI0
      (T.definable.binary_comp (.const (x + 1)) (.var 0))
      ((T.definable.binary_comp (.const x) (.var 0)).add
        (C.definable.binary_comp (.const x) (.var 0)))
      (hT (x + 1)) ((hT x).add (hC x))
      (fun i _ ↦ (R.spec_binary i).2 x hx) D le_rfl
  have hsT : IsInternalSum B (fun x ↦ C.sum ![x, D]) (fun x ↦ T.sum ![x, D]) :=
    ⟨htzero, htstep⟩
  have hFT : F D = T.sum ![B, D] :=
    IsInternalSum.congr hI0 hF (T.definable.binary_comp (.const B) (.var 0))
      hsF (hT B) (fun _ _ ↦ rfl) D le_rfl
  have hTG : T.sum ![B, D] = G B :=
    IsInternalSum.congr hI0 (T.definable.binary_comp (.var 0) (.const D)) hG
      hsT hsG (fun _ _ ↦ rfl) B le_rfl
  exact hFT.trans hTG

end Pigeonhole_Principle
