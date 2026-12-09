module

public import Pigeonhole_Principle.CodedRadixProducts
public import Pigeonhole_Principle.ThinningRadixTuples
public import Pigeonhole_Principle.BinaryStringPrefixes

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem radix_child_lt {B N x g : M} (hx : x < B) (hg : g < N) :
    x + B * g < B * N := by
  calc
    x + B * g = B * g + x := add_comm _ _
    _ < B * g + B := add_lt_add_right hx _
    _ = B * (g + 1) := by ring
    _ ≤ B * N := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hg) zero_le

theorem radix_child_decode {B x g : M} (hx : x < B) :
    divM (x + B * g) B = g ∧ modM (x + B * g) B = x :=
  divM_eq_and_modM_eq (by ac_rfl) hx

theorem modM_of_lt {B x : M} (hx : x < B) : modM x B = x :=
  (divM_eq_and_modM_eq (q := 0) (r := x) (by rw [mul_zero, zero_add]) hx).2

theorem exists_fullMask (hI0 : ModelsISigma 0 M ∅) (B : M) :
    ∃ C < exp2 B, (∀ x < B, bitM C x = 1) ∧ cardMask B C = B := by
  have hp : Delta0Definable (fun _ : Fin 1 → M ↦ (0 : M) = 0) :=
    (Delta0Function.const 0).eq (.const 0)
  obtain ⟨C, hC, hCs⟩ := hp.exists_bitmask hI0 B
  have hbits : ∀ x < B, bitM C x = 1 := fun x hx ↦ (hCs x hx).mpr rfl
  exact ⟨C, hC, hbits, cardMask_eq_endpoint_of_all_bits hI0 B C hbits⟩

theorem exists_radix_fiber_masks (hI0 : ModelsISigma 0 M ∅)
    (B N : M) (hB : 0 < B) :
    ∃ E : M → M, Delta0Function (fun v : Fin 1 → M ↦ E (v 0)) ∧
      (∀ x, E x < exp2 (B * N)) ∧ (∀ x, cardMask (B * N) (E x) = N) ∧
      ∀ x z, z < B * N → (bitM (E x) z = 1 ↔ modM z B = modM x B) := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦ modM (v 1) B = modM (v 0) B) :=
    (Thinning.delta0_remainder hI0 (.var 1) (.const B)).eq
      (Thinning.delta0_remainder hI0 (.var 0) (.const B))
  obtain ⟨E, hE, hEb, hEs⟩ := hp.exists_bitmask_function hI0 (B * N)
  have hbits (x z : M) (hz : z < B * N) :
      bitM (E ![x]) z = 1 ↔ modM z B = modM x B := hEs ![x] z hz
  obtain ⟨A, _hA, hAbits, hAcard⟩ := exists_fullMask hI0 N
  have hcard (x : M) : cardMask (B * N) (E ![x]) = N := by
    let r := modM x B
    have hr : r < B := modM_lt hI0 hB
    let f : M → M := fun g ↦ r + B * g
    have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
      (Delta0Function.const r).add ((Delta0Function.const B).mul (.var 0))
    obtain ⟨D, _hD, hDc, hDs⟩ := exists_injective_image_mask hI0 N A (B * N) f hf
      (fun g hg _hAg ↦ radix_child_lt hr hg)
      (fun g _hg _hAg g' _hg' _hAg' he ↦ (radix_two_injective hI0 hr hr he).2)
    have he : cardMask (B * N) (E ![x]) = cardMask (B * N) D := by
      apply cardMask_congr_of_one_iff hI0
      intro z hz
      rw [hbits x z hz, hDs z hz]
      constructor
      · intro hmod
        have hg := BinaryString.divM_lt_of_lt_mul hI0 hB hz
        refine ⟨divM z B, hg, hAbits _ hg, ?_⟩
        change modM x B + B * divM z B = z
        rw [← hmod, add_comm]
        exact mul_divM_add_modM hI0 hB
      · rintro ⟨g, _hg, _hAg, hfg⟩
        rw [← hfg]
        exact (radix_child_decode hr).2
    exact he.trans (hDc.trans hAcard)
  exact ⟨fun x ↦ E ![x],
    hE.congr (fun v ↦ congrArg E (by ext j; fin_cases j; rfl)),
    fun x ↦ hEb ![x], hcard, hbits⟩

structure RadixFibers (B N : M) where
  mask : M → M
  definable : Delta0Function (fun v : Fin 1 → M ↦ mask (v 0))
  bound : ∀ x, mask x < exp2 (B * N)
  card : ∀ x, cardMask (B * N) (mask x) = N
  bits : ∀ x z, z < B * N → (bitM (mask x) z = 1 ↔ modM z B = modM x B)

noncomputable def radixFibers (hI0 : ModelsISigma 0 M ∅) (B N : M) (hB : 0 < B) :
    RadixFibers B N := by
  classical
  let E := Classical.choose (exists_radix_fiber_masks hI0 B N hB)
  have hE := Classical.choose_spec (exists_radix_fiber_masks hI0 B N hB)
  exact ⟨E, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2⟩

theorem RadixFibers.child_mem {B N : M} (E : RadixFibers B N)
    {x g : M} (hx : x < B) (hg : g < N) :
    bitM (E.mask x) (x + B * g) = 1 := by
  apply (E.bits x _ (radix_child_lt hx hg)).mpr
  rw [(radix_child_decode hx).2, modM_of_lt hx]

theorem RadixFibers.child_eq (hI0 : ModelsISigma 0 M ∅)
    {B N : M} (E : RadixFibers B N) {x z : M} (hx : x < B) (hz : z < B * N)
    (hEz : bitM (E.mask x) z = 1) :
    z = x + B * divM z B := by
  have hm := (E.bits x z hz).mp hEz
  rw [modM_of_lt hx] at hm
  calc
    z = B * divM z B + modM z B := (mul_divM_add_modM hI0 (lt_of_le_of_lt zero_le hx)).symm
    _ = x + B * divM z B := by rw [hm, add_comm]

end Pigeonhole_Principle.RandomBlock
