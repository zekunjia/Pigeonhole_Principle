module

public import Pigeonhole_Principle.InternalCardinality
public import Pigeonhole_Principle.PairColor

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem cardMask_partition (hI0 : ModelsISigma 0 M ∅) (B A D E : M)
    (hbits : ∀ x < B, bitM D x + bitM E x = bitM A x) :
    cardMask B D + cardMask B E = cardMask B A := by
  have hdef : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ B → cardMask (v 0) D + cardMask (v 0) E = cardMask (v 0) A) :=
    ((Delta0Function.var 0).le (.const B)).imp
      (((Delta0Function.card hI0 (.var 0) (.const D)).add
        (Delta0Function.card hI0 (.var 0) (.const E))).eq
        (Delta0Function.card hI0 (.var 0) (.const A)))
  have hzero (C : M) : cardMask 0 C = 0 :=
    le_antisymm (cardMask_le hI0 0 C) zero_le
  have hbase : (0 : M) ≤ B → cardMask 0 D + cardMask 0 E = cardMask 0 A := by
    simp only [hzero, zero_add, implies_true]
  have hstep (x : M)
      (hx : x ≤ B → cardMask x D + cardMask x E = cardMask x A)
      (hxB : x + 1 ≤ B) :
      cardMask (x + 1) D + cardMask (x + 1) E = cardMask (x + 1) A := by
    have hxlt : x < B := add_one_le_iff.mp hxB
    rw [cardMask_succ hI0, cardMask_succ hI0, cardMask_succ hI0]
    calc
      cardMask x D + bitM D x + (cardMask x E + bitM E x) =
          (cardMask x D + cardMask x E) + (bitM D x + bitM E x) := by ac_rfl
      _ = cardMask x A + bitM A x := by rw [hx hxlt.le, hbits x hxlt]
  exact hdef.induction hI0 hbase hstep B le_rfl

theorem two_mul_left_le_of_partition {d e v : M}
    (hpart : d + e = v) (hhalf : v ≤ 2 * e) : 2 * d ≤ v := by
  have hde : d ≤ e := by
    apply (add_le_add_iff_right e).mp
    simpa only [← hpart, two_mul] using hhalf
  calc
    2 * d = d + d := two_mul d
    _ ≤ d + e := add_le_add le_rfl hde
    _ = v := hpart

theorem le_divM_two_of_two_mul_le (hI0 : ModelsISigma 0 M ∅) {d V : M}
    (hd : 2 * d ≤ V) : d ≤ divM V 2 := by
  have heq := mul_divM_add_modM hI0 (a := V) (b := (2 : M)) ExpArith.two_pos
  have hr := modM_lt hI0 (a := V) (b := (2 : M)) ExpArith.two_pos
  by_contra h
  have hsucc : divM V 2 + 1 ≤ d := add_one_le_iff.mpr (lt_of_not_ge h)
  have hlow : 2 * (divM V 2 + 1) ≤ V :=
    le_trans (mul_le_mul_of_nonneg_left hsucc zero_le) hd
  have hhigh : V < 2 * (divM V 2 + 1) := by
    calc
      V = 2 * divM V 2 + modM V 2 := heq.symm
      _ < 2 * divM V 2 + 2 := add_lt_add_of_le_of_lt le_rfl hr
      _ = 2 * (divM V 2 + 1) := by rw [mul_add, mul_one]
  exact not_lt_of_ge hlow hhigh

theorem two_mul_divM_two_le (hI0 : ModelsISigma 0 M ∅) (V : M) :
    2 * divM V 2 ≤ V := by
  calc
    2 * divM V 2 ≤ 2 * divM V 2 + modM V 2 := le_self_add
    _ = V := mul_divM_add_modM hI0 ExpArith.two_pos

end Pigeonhole_Principle
