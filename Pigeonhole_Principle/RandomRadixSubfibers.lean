module

public import Pigeonhole_Principle.RandomRadixFibers

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_radix_subfiber_masks (hI0 : ModelsISigma 0 M ∅)
    (B N : M) (hB : 0 < B) (F : M → M)
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0))) :
    ∃ E : M → M, Delta0Function (fun v : Fin 1 → M ↦ E (v 0)) ∧
      (∀ x, E x < exp2 (B * N)) ∧
      (∀ x, cardMask (B * N) (E x) = cardMask N (F x)) ∧
      ∀ x z, z < B * N → (bitM (E x) z = 1 ↔
        modM z B = modM x B ∧ bitM (F x) (divM z B) = 1) := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      modM (v 1) B = modM (v 0) B ∧ bitM (F (v 0)) (divM (v 1) B) = 1) :=
    ((Thinning.delta0_remainder hI0 (.var 1) (.const B)).eq
      (Thinning.delta0_remainder hI0 (.var 0) (.const B))).and
      ((Delta0Function.bit hI0 (hF.reindex (fun _ : Fin 1 ↦ (0 : Fin 2)))
        (.quotient hI0 (.var 1) (.const B))).eq (.const 1))
  obtain ⟨E, hE, hEb, hEs⟩ := hp.exists_bitmask_function hI0 (B * N)
  have hbits (x z : M) (hz : z < B * N) :
      bitM (E ![x]) z = 1 ↔
        modM z B = modM x B ∧ bitM (F x) (divM z B) = 1 := hEs ![x] z hz
  have hcard (x : M) : cardMask (B * N) (E ![x]) = cardMask N (F x) := by
    let r := modM x B
    have hr : r < B := modM_lt hI0 hB
    let f : M → M := fun g ↦ r + B * g
    have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
      (Delta0Function.const r).add ((Delta0Function.const B).mul (.var 0))
    obtain ⟨D, _hD, hDc, hDs⟩ := exists_injective_image_mask hI0 N (F x) (B * N) f hf
      (fun g hg _hFg ↦ radix_child_lt hr hg)
      (fun g _hg _hFg g' _hg' _hFg' he ↦ (radix_two_injective hI0 hr hr he).2)
    have he : cardMask (B * N) (E ![x]) = cardMask (B * N) D := by
      apply cardMask_congr_of_one_iff hI0
      intro z hz
      rw [hbits x z hz, hDs z hz]
      constructor
      · rintro ⟨hmod, hFg⟩
        have hg := BinaryString.divM_lt_of_lt_mul hI0 hB hz
        refine ⟨divM z B, hg, hFg, ?_⟩
        change modM x B + B * divM z B = z
        rw [← hmod, add_comm]
        exact mul_divM_add_modM hI0 hB
      · rintro ⟨g, _hg, hFg, hfg⟩
        rw [← hfg]
        exact ⟨(radix_child_decode hr).2, by simpa only [f, (radix_child_decode hr).1] using hFg⟩
    exact he.trans hDc
  exact ⟨fun x ↦ E ![x],
    hE.congr (fun v ↦ congrArg E (by ext j; fin_cases j; rfl)),
    fun x ↦ hEb ![x], hcard, hbits⟩

end Pigeonhole_Principle.RandomBlock
