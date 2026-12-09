module

public import Pigeonhole_Principle.InternalCoverBounds

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_matching_mask_family (hI0 : ModelsISigma 0 M ∅)
    (K I F : M) (h : M → M)
    (hh : Delta0Function (fun v : Fin 1 → M ↦ h (v 0))) :
    ∃ C : M → M, Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      (∀ r, C r < exp2 I) ∧
      ∀ r g, g < I → (bitM (C r) g = 1 ↔ bitM F g = 1 ∧ seqAt K g r = h g) := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      bitM F (v 1) = 1 ∧ seqAt K (v 1) (v 0) = h (v 1)) :=
    ((Delta0Function.bit hI0 (.const F) (.var 1)).eq (.const 1)).and
      ((Delta0Function.seq hI0 (.const K) (.var 1) (.var 0)).eq (hh.onVar 1))
  obtain ⟨C, hC, hCb, hCs⟩ := hp.exists_bitmask_function hI0 I
  exact ⟨fun r ↦ C ![r], hC.congr (fun v ↦ congrArg C (by ext j; fin_cases j; rfl)),
    fun r ↦ hCb ![r], fun r g hg ↦ hCs ![r] g hg⟩

theorem exists_thin_matching_avoidance (hI0 : ModelsISigma 0 M ∅)
    (K I F S : M) (hS : 0 < S) (h : M → M)
    (hh : Delta0Function (fun v : Fin 1 → M ↦ h (v 0))) :
    ∃ C : M → M, Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      (∀ r, C r < exp2 I) ∧
      (∀ r g, g < I → (bitM (C r) g = 1 ↔ bitM F g = 1 ∧ seqAt K g r = h g)) ∧
      ∃ B < exp2 S,
        (∀ r < S, bitM B r = 1 ↔ (2 * S) * cardMask I (C r) < cardMask I F) ∧
        ∃ W < exp2 I, cardMask I F ≤ 2 * cardMask I W ∧
          ∀ g < I, bitM W g = 1 ↔ bitM F g = 1 ∧
            ∀ r < S, bitM B r = 1 → seqAt K g r ≠ h g := by
  obtain ⟨C, hC, hCb, hCs⟩ := exists_matching_mask_family hI0 K I F h hh
  have hb : Delta0Definable (fun v : Fin 1 → M ↦
      (2 * S) * cardMask I (C (v 0)) < cardMask I F) :=
    ((Delta0Function.const (2 * S)).mul (.card hI0 (.const I) hC)).lt (.const (cardMask I F))
  obtain ⟨B, hBb, hBs⟩ := hb.exists_bitmask hI0 S
  have hd : Delta0Definable (fun v : Fin 2 → M ↦
      bitM B (v 0) = 1 ∧ bitM (C (v 0)) (v 1) = 1) :=
    ((Delta0Function.bit hI0 (.const B) (.var 0)).eq (.const 1)).and
      ((Delta0Function.bit hI0 (hC.onVar 0) (.var 1)).eq (.const 1))
  obtain ⟨D, hD, _hDb, hDs⟩ := hd.exists_bitmask_function hI0 I
  have hDu : Delta0Function (fun v : Fin 1 → M ↦ D ![v 0]) :=
    hD.congr (fun v ↦ congrArg D (by ext j; fin_cases j; rfl))
  have hbits (r g : M) (hg : g < I) :
      bitM (D ![r]) g = 1 ↔ bitM B r = 1 ∧ bitM (C r) g = 1 := hDs ![r] g hg
  have hDF (r : M) (_hr : r < S) : MaskSubset I (D ![r]) F := by
    intro g hg hDg
    exact ((hCs r g hg).mp ((hbits r g hg).mp hDg).2).1
  have hsmall (r : M) (hr : r < S) :
      (2 * S) * cardMask I (D ![r]) ≤ cardMask I F := by
    by_cases hBr : bitM B r = 1
    · have heq : cardMask I (D ![r]) = cardMask I (C r) := by
        apply cardMask_congr_of_one_iff hI0
        intro g hg
        simpa only [hBr, true_and] using hbits r g hg
      rw [heq]
      exact ((hBs r hr).mp hBr).le
    · have heq : cardMask I (D ![r]) = 0 :=
        BinaryString.cardMask_eq_zero_of_no_bits hI0
          (fun g hg hDg ↦ hBr ((hbits r g hg).mp hDg).1)
      rw [heq, mul_zero]
      exact zero_le
  obtain ⟨W, hWb, hWcard, hWs⟩ := exists_half_avoiding_cover hI0 I F S hS
    (fun r ↦ D ![r]) hDu hDF hsmall
  refine ⟨C, hC, hCb, hCs, B, hBb, hBs, W, hWb, hWcard, fun g hg ↦ ?_⟩
  rw [hWs g hg]
  constructor
  · rintro ⟨hFg, havoid⟩
    refine ⟨hFg, fun r hr hBr hmatch ↦ ?_⟩
    exact havoid r hr ((hbits r g hg).mpr ⟨hBr, (hCs r g hg).mpr ⟨hFg, hmatch⟩⟩)
  · rintro ⟨hFg, havoid⟩
    refine ⟨hFg, fun r hr hDg ↦ ?_⟩
    obtain ⟨hBr, hCg⟩ := (hbits r g hg).mp hDg
    exact havoid r hr hBr ((hCs r g hg).mp hCg).2

end Pigeonhole_Principle.RandomBlock
