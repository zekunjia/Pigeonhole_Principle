module

public import Pigeonhole_Principle.CardinalPartitions
public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def IsMaskDifference (B A C D : M) : Prop :=
  D < exp2 B ∧ ∀ x < B, bitM D x = 1 ↔ bitM A x = 1 ∧ bitM C x ≠ 1

theorem exists_maskDifference (hI0 : ModelsISigma 0 M ∅) (B A C : M) :
    ∃ D : M, IsMaskDifference B A C D := by
  have hA : Delta0Definable (fun v : Fin 1 → M ↦ bitM A (v 0) = 1) :=
    (Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1)
  have hC : Delta0Definable (fun v : Fin 1 → M ↦ bitM C (v 0) ≠ 1) :=
    ((Delta0Function.bit hI0 (.const C) (.var 0)).eq (.const 1)).not
  exact (hA.and hC).exists_bitmask hI0 B

theorem MaskSubset.card_le (hI0 : ModelsISigma 0 M ∅) {B A C : M}
    (hAC : MaskSubset B A C) : cardMask B A ≤ cardMask B C := by
  apply cardMask_le_of_bits_le hI0
  intro x hx
  rcases bitM_eq_zero_or_one hI0 A x with hz | ho
  · rw [hz]
    exact zero_le
  · rw [ho, hAC x hx ho]

theorem IsMaskDifference.card (hI0 : ModelsISigma 0 M ∅) {B A C D : M}
    (hD : IsMaskDifference B A C D) (hCA : MaskSubset B C A) :
    cardMask B C + cardMask B D = cardMask B A := by
  apply cardMask_partition hI0
  intro x hx
  have hd := hD.2 x hx
  have hs := hCA x hx
  rcases bitM_eq_zero_or_one hI0 A x with ha | ha <;>
    rcases bitM_eq_zero_or_one hI0 C x with hc | hc <;>
    rcases bitM_eq_zero_or_one hI0 D x with hd' | hd' <;> simp_all

theorem IsMaskDifference.subset_left {B A C D : M}
    (hD : IsMaskDifference B A C D) : MaskSubset B D A :=
  fun x hx hbit ↦ ((hD.2 x hx).mp hbit).1

end Pigeonhole_Principle
