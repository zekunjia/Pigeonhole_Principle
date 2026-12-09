module

public import Pigeonhole_Principle.BinaryStringDefinability
public import Pigeonhole_Principle.InjectiveCodedImages

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

theorem prefix_at_level_iff (hI0 : ModelsISigma 0 M ∅) {σ L u : M}
    (hu : u < exp2 L) (hl : length σ ≤ L) :
    Prefix σ (mk L u) ↔ ∃ r < exp2 (subM L (length σ)),
      u = exp2 (subM L (length σ)) * value σ + r := by
  rw [prefix_iff_restrict hI0]
  have hv : Valid (mk L u) := valid_mk hI0 hu
  have hl' : length σ ≤ length (mk L u) := by simpa only [length_mk hI0] using hl
  rw [and_iff_right hv, and_iff_right hl']
  constructor
  · intro heq
    have hval := congrArg value heq
    simp only [restrict, length_mk hI0, value_mk hI0] at hval
    refine ⟨modM u (exp2 (subM L (length σ))), modM_lt hI0 (exp2_pos _), ?_⟩
    have h := mul_divM_add_modM hI0 (a := u) (exp2_pos (subM L (length σ)))
    rw [hval] at h
    exact h.symm
  · rintro ⟨r, hr, heq⟩
    have hq := (divM_eq_and_modM_eq heq hr).1
    simp only [restrict, length_mk hI0, value_mk hI0, hq]
    exact mk_length_value hI0 σ

theorem append_value_lt {σ L r : M} (hσ : Valid σ) (hl : length σ ≤ L)
    (hr : r < exp2 (subM L (length σ))) :
    exp2 (subM L (length σ)) * value σ + r < exp2 L := by
  calc exp2 (subM L (length σ)) * value σ + r <
      exp2 (subM L (length σ)) * value σ + exp2 (subM L (length σ)) :=
        add_lt_add_right hr _
    _ = exp2 (subM L (length σ)) * (value σ + 1) := by ring
    _ ≤ exp2 (subM L (length σ)) * exp2 (length σ) :=
      mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hσ) zero_le
    _ = exp2 L := by rw [← exp2_add, subM_add_cancel hl]

def IsLevelCylinderMask (σ L A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ u < exp2 L, bitM A u = 1 ↔ Prefix σ (mk L u)

theorem exists_levelCylinderMask (hI0 : ModelsISigma 0 M ∅) (σ L : M) :
    ∃ A : M, IsLevelCylinderMask σ L A := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ Prefix σ (mk L (v 0))) :=
    (prefix_definable hI0).comp ![fun _ ↦ σ, fun v ↦ mk L (v 0)]
      (by intro i; fin_cases i; exact .const σ; exact .pair hI0 (.const L) (.var 0))
  exact hd.exists_bitmask hI0 (exp2 L)

theorem levelCylinder_card (hI0 : ModelsISigma 0 M ∅) {σ L A : M}
    (hσ : Valid σ) (hl : length σ ≤ L) (hA : IsLevelCylinderMask σ L A) :
    cardMask (exp2 L) A = exp2 (subM L (length σ)) := by
  let D := exp2 (subM L (length σ))
  obtain ⟨F, _hF, hcard, hfull⟩ := exists_full_mask hI0 D
  let f : M → M := fun r ↦ D * value σ + r
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
    (Delta0Function.const (D * value σ)).add (.var 0)
  have himage : ∀ u < exp2 L, bitM A u = 1 ↔ ∃ r < D, bitM F r = 1 ∧ f r = u := by
    intro u hu
    rw [hA.2 u hu, prefix_at_level_iff hI0 hu hl]
    constructor
    · rintro ⟨r, hr, heq⟩
      exact ⟨r, hr, hfull r hr, heq.symm⟩
    · rintro ⟨r, hr, _, heq⟩
      exact ⟨r, hr, heq.symm⟩
  have hcount := cardMask_definable_injective_image hI0 D F (exp2 L) A f hf
    (fun _ hr _ ↦ append_value_lt hσ hl hr)
    (fun _ _ _ _ _ _ heq ↦ add_left_cancel heq) himage
  exact hcount.trans hcard

theorem disjoint_levelCylinders {σ τ L u : M}
    (hσ : Prefix σ (mk L u)) (hτ : Prefix τ (mk L u))
    (hinc : ¬ Prefix σ τ ∧ ¬ Prefix τ σ) : False :=
  (hσ.comparable hτ).elim hinc.1 hinc.2

end Pigeonhole_Principle.BinaryString
