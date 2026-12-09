module

public import Pigeonhole_Principle.CodedUltrapowerInduction

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem induction_of_bounded_truth_masks (hI0 : ModelsISigma 0 M ∅)
    {P : M → Prop}
    (hcode : ∀ a : M, ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ P x)
    (hzero : P 0) (hstep : ∀ x : M, P x → P (x + 1)) : ∀ x : M, P x := by
  intro a
  by_contra hnot
  obtain ⟨A, _hA, hbits⟩ := hcode (a + 1)
  have hpred : Delta0Definable (fun v : Fin 1 → M ↦ bitM A (v 0) = 1) :=
    (Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1)
  have h0 : bitM A 0 = 1 :=
    (hbits 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one a))).mpr hzero
  have ha : bitM A a ≠ 1 :=
    fun ha ↦ hnot ((hbits a (ExpArith.lt_add_one a)).mp ha)
  obtain ⟨x, hx, hPx, hPnext⟩ := hpred.exists_step_failure_below hI0 h0 ha
  have hxa : x < a + 1 := hx.trans (ExpArith.lt_add_one a)
  have hxnext : x + 1 < a + 1 := add_lt_add_of_lt_of_le hx le_rfl
  exact hPnext ((hbits (x + 1) hxnext).mpr (hstep x ((hbits x hxa).mp hPx)))

end Pigeonhole_Principle
