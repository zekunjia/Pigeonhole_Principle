module

public import Pigeonhole_Principle.CodedPartitionSums
public import Pigeonhole_Principle.BoundedChoiceFunctions
public import Pigeonhole_Principle.CodedMaskDifferences
public import Pigeonhole_Principle.CodedUltrapowerBoundedLos

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem weighted_card_le_of_cover (hI0 : ModelsISigma 0 M ∅)
    (I A S c D : M) (hS : 0 < S) (C : M → M)
    (hC : Delta0Function (fun v : Fin 1 → M ↦ C (v 0)))
    (hcover : ∀ x < I, bitM A x = 1 → ∃ r < S, bitM (C r) x = 1)
    (hbound : ∀ r < S, c * cardMask I (C r) ≤ D) :
    c * cardMask I A ≤ S * D := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      v 0 < I ∧ bitM A (v 0) = 1 → bitM (C (v 1)) (v 0) = 1) :=
    (((Delta0Function.var 0).lt (.const I)).and
      ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1))).imp
      ((Delta0Function.bit hI0 (hC.onVar 1) (.var 0)).eq (.const 1))
  have hex (x : M) : ∃ r < S, x < I ∧ bitM A x = 1 → bitM (C r) x = 1 := by
    by_cases hx : x < I ∧ bitM A x = 1
    · obtain ⟨r, hr, hCr⟩ := hcover x hx.1 hx.2
      exact ⟨r, hr, fun _ ↦ hCr⟩
    · exact ⟨0, hS, fun h ↦ (hx h).elim⟩
  obtain ⟨f, hf, hfs⟩ := hp.exists_bounded_choice_function hI0 S hex
  have hj : Delta0Definable (fun v : Fin 2 → M ↦
      bitM A (v 1) = 1 ∧ f (v 1) = v 0) :=
    ((Delta0Function.bit hI0 (.const A) (.var 1)).eq (.const 1)).and
      ((hf.onVar 1).eq (.var 0))
  obtain ⟨J, hJ, _hJb, hJs⟩ := hj.exists_bitmask_function hI0 I
  have hbits (r x : M) (hx : x < I) :
      bitM (J ![r]) x = 1 ↔ bitM A x = 1 ∧ f x = r := by
    exact hJs ![r] x hx
  have hJu : Delta0Function (fun v : Fin 1 → M ↦ J ![v 0]) :=
    hJ.congr (fun v ↦ congrArg J (by ext j; fin_cases j; rfl))
  have hJcover : ∀ x < I, bitM A x = 1 ↔ ∃ r < S, bitM (J ![r]) x = 1 := by
    intro x hx
    constructor
    · intro hAx
      exact ⟨f x, (hfs x).1, (hbits (f x) x hx).mpr ⟨hAx, rfl⟩⟩
    · rintro ⟨r, _hr, hJx⟩
      exact ((hbits r x hx).mp hJx).1
  have hJunique : ∀ r < S, ∀ r' < S, ∀ x < I,
      bitM (J ![r]) x = 1 → bitM (J ![r']) x = 1 → r = r' := by
    intro r _hr r' _hr' x hx hr hr'
    exact ((hbits r x hx).mp hr).2.symm.trans ((hbits r' x hx).mp hr').2
  obtain ⟨F, hF, hFs, htotal⟩ := exists_partition_card_sum hI0 I S A
    (fun r ↦ J ![r]) hJu hJcover hJunique
  rw [← htotal]
  refine IsInternalSum.mono hI0 (F := fun t ↦ c * F t) (G := fun t ↦ t * D)
    ((Delta0Function.const c).mul hF) ((Delta0Function.var 0).mul (.const D))
    (hFs.mul_left c) (IsInternalSum.constant S D) (fun r hr ↦ ?_) S le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left (MaskSubset.card_le hI0 ?_) zero_le) (hbound r hr)
  intro x hx hJx
  obtain ⟨hAx, hfx⟩ := (hbits r x hx).mp hJx
  have hh : bitM (C (f x)) x = 1 := (hfs x).2 ⟨hx, hAx⟩
  rwa [hfx] at hh

theorem exists_half_avoiding_cover (hI0 : ModelsISigma 0 M ∅)
    (I F S : M) (hS : 0 < S) (C : M → M)
    (hC : Delta0Function (fun v : Fin 1 → M ↦ C (v 0)))
    (hCF : ∀ r < S, MaskSubset I (C r) F)
    (hsmall : ∀ r < S, (2 * S) * cardMask I (C r) ≤ cardMask I F) :
    ∃ W < exp2 I, cardMask I F ≤ 2 * cardMask I W ∧
      ∀ x < I, bitM W x = 1 ↔ bitM F x = 1 ∧
        ∀ r < S, bitM (C r) x ≠ 1 := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦ ∃ r < S, bitM (C r) (v 0) = 1) := by
    have hd : Delta0Definable (fun v : Fin 2 → M ↦ bitM (C (v 1)) (v 0) = 1) :=
      (Delta0Function.bit hI0 (hC.onVar 1) (.var 0)).eq (.const 1)
    exact (hd.bounded_ex (.const S)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨E, _hEb, hEs⟩ := hp.exists_bitmask hI0 I
  have hEF : MaskSubset I E F := by
    intro x hx hEx
    obtain ⟨r, hr, hCx⟩ := (hEs x hx).mp hEx
    exact hCF r hr x hx hCx
  have hupper := weighted_card_le_of_cover hI0 I E S (2 * S) (cardMask I F) hS C hC
    (fun x hx hEx ↦ (hEs x hx).mp hEx) hsmall
  have hhalf : 2 * cardMask I E ≤ cardMask I F := by
    apply (mul_le_mul_iff_right₀ hS).mp
    simpa only [mul_assoc, mul_comm (2 : M) S] using hupper
  obtain ⟨W, hW⟩ := exists_maskDifference hI0 I F E
  have hpart := hW.card hI0 hEF
  have hEW : cardMask I E ≤ cardMask I W := by
    apply (add_le_add_iff_left (cardMask I E)).mp
    simpa only [two_mul, ← hpart] using hhalf
  have hlarge : cardMask I F ≤ 2 * cardMask I W := by
    calc
      cardMask I F = cardMask I E + cardMask I W := hpart.symm
      _ ≤ cardMask I W + cardMask I W := add_le_add hEW le_rfl
      _ = 2 * cardMask I W := (two_mul _).symm
  refine ⟨W, hW.1, hlarge, fun x hx ↦ ?_⟩
  rw [hW.2 x hx]
  constructor
  · rintro ⟨hFx, hEx⟩
    exact ⟨hFx, fun r hr hCx ↦ hEx ((hEs x hx).mpr ⟨r, hr, hCx⟩)⟩
  · rintro ⟨hFx, hno⟩
    refine ⟨hFx, fun hEx ↦ ?_⟩
    obtain ⟨r, hr, hCx⟩ := (hEs x hx).mp hEx
    exact hno r hr hCx

end Pigeonhole_Principle
