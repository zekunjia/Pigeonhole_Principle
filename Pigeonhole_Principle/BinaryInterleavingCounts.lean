module

public import Pigeonhole_Principle.BinaryInterleavingValues
public import Pigeonhole_Principle.InjectiveCodedImages
public import Pigeonhole_Principle.CodedPartitionSums

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem interleave_fiber_card (hI0 : ModelsISigma 0 M ∅) {n u D J C : M}
    (hu : u < exp2 n)
    (hJ : ∀ w < exp2 (2 * n), bitM J w = 1 ↔
      columnValue 0 n w = u ∧ bitM D w = 1)
    (hC : ∀ v < exp2 n, bitM C v = 1 ↔ bitM D (interleaveValue n u v) = 1) :
    cardMask (exp2 (2 * n)) J = cardMask (exp2 n) C := by
  let f : M → M := fun v ↦ interleaveValue n u v
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
    (interleaveValue_definable hI0).comp
      ![(fun _ : Fin 1 → M ↦ n), (fun _ ↦ u), (fun v ↦ v 0)]
      (by intro i; fin_cases i; exact .const n; exact .const u; exact .var 0)
  apply cardMask_definable_injective_image hI0 (exp2 n) C (exp2 (2 * n)) J f hf
  · intro v _hv _hCv
    exact interleaveValue_lt hI0 _ _ _
  · intro v hv _hvC v' hv' _hv'C h
    exact (interleaveValue_injective hI0 hu hv hu hv' h).2
  · intro w hw
    rw [hJ w hw]
    constructor
    · rintro ⟨hwu, hDw⟩
      refine ⟨columnValue 1 n w, columnValue_lt hI0 _ _ _, ?_, ?_⟩
      · apply (hC _ (columnValue_lt hI0 _ _ _)).mpr
        rwa [← hwu, interleaveValue_columnValues hI0 hw]
      · change interleaveValue n u (columnValue 1 n w) = w
        rw [← hwu, interleaveValue_columnValues hI0 hw]
    · rintro ⟨v, hv, hCv, rfl⟩
      exact ⟨columnValue_interleaveValue_even hI0 hu, (hC v hv).mp hCv⟩

theorem exists_interleave_section_masks (hI0 : ModelsISigma 0 M ∅) (n D : M) :
    ∃ C : M → M, Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      (∀ u, C u < exp2 (exp2 n)) ∧
      ∀ u v, v < exp2 n →
        (bitM (C u) v = 1 ↔ bitM D (interleaveValue n u v) = 1) := by
  have hf : Delta0Function (fun v : Fin 2 → M ↦ interleaveValue n (v 0) (v 1)) :=
    (interleaveValue_definable hI0).comp
      ![(fun _ : Fin 2 → M ↦ n), (fun v ↦ v 0), (fun v ↦ v 1)]
      (by intro i; fin_cases i; exact .const n; exact .var 0; exact .var 1)
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      bitM D (interleaveValue n (v 0) (v 1)) = 1) :=
    (Delta0Function.bit hI0 (.const D) hf).eq (.const 1)
  obtain ⟨C, hC, hCb, hCs⟩ := hp.exists_bitmask_function hI0 (exp2 n)
  refine ⟨fun u ↦ C ![u], ?_, fun u ↦ hCb ![u], fun u v hv ↦ ?_⟩
  · exact hC.congr fun v ↦ congrArg C (by ext i; fin_cases i; rfl)
  · exact hCs ![u] v hv

theorem exists_interleave_fiber_masks (hI0 : ModelsISigma 0 M ∅) (n D : M) :
    ∃ J : M → M, Delta0Function (fun v : Fin 1 → M ↦ J (v 0)) ∧
      (∀ u, J u < exp2 (exp2 (2 * n))) ∧
      ∀ u w, w < exp2 (2 * n) →
        (bitM (J u) w = 1 ↔ columnValue 0 n w = u ∧ bitM D w = 1) := by
  have hf : Delta0Function (fun v : Fin 2 → M ↦ columnValue 0 n (v 1)) :=
    (columnValue_definable hI0 0).binary_comp (.const n) (.var 1)
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      columnValue 0 n (v 1) = v 0 ∧ bitM D (v 1) = 1) :=
    (hf.eq (.var 0)).and ((Delta0Function.bit hI0 (.const D) (.var 1)).eq (.const 1))
  obtain ⟨J, hJ, hJb, hJs⟩ := hp.exists_bitmask_function hI0 (exp2 (2 * n))
  refine ⟨fun u ↦ J ![u], ?_, fun u ↦ hJb ![u], fun u w hw ↦ ?_⟩
  · exact hJ.congr fun v ↦ congrArg J (by ext i; fin_cases i; rfl)
  · exact hJs ![u] w hw

theorem exists_interleave_fiber_sum (hI0 : ModelsISigma 0 M ∅) (n D : M) :
    ∃ C F : M → M,
      Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) ∧
      (∀ u, C u < exp2 (exp2 n)) ∧
      (∀ u v, v < exp2 n →
        (bitM (C u) v = 1 ↔ bitM D (interleaveValue n u v) = 1)) ∧
      IsInternalSum (exp2 n) (fun u ↦ cardMask (exp2 n) (C u)) F ∧
      F (exp2 n) = cardMask (exp2 (2 * n)) D := by
  obtain ⟨C, hC, hCb, hCs⟩ := exists_interleave_section_masks hI0 n D
  obtain ⟨J, hJ, _hJb, hJs⟩ := exists_interleave_fiber_masks hI0 n D
  have hcover : ∀ w < exp2 (2 * n), bitM D w = 1 ↔
      ∃ u < exp2 n, bitM (J u) w = 1 := by
    intro w hw
    constructor
    · intro hDw
      exact ⟨columnValue 0 n w, columnValue_lt hI0 _ _ _,
        (hJs _ w hw).mpr ⟨rfl, hDw⟩⟩
    · rintro ⟨u, _hu, hJu⟩
      exact ((hJs u w hw).mp hJu).2
  have hunique : ∀ u < exp2 n, ∀ u' < exp2 n, ∀ w < exp2 (2 * n),
      bitM (J u) w = 1 → bitM (J u') w = 1 → u = u' := by
    intro u _hu u' _hu' w hw hJu hJu'
    exact ((hJs u w hw).mp hJu).1.symm.trans ((hJs u' w hw).mp hJu').1
  obtain ⟨F, hF, hsF, hFD⟩ := exists_partition_card_sum hI0
    (exp2 (2 * n)) (exp2 n) D J hJ hcover hunique
  refine ⟨C, F, hC, hF, hCb, hCs, ⟨hsF.1, ?_⟩, hFD⟩
  intro u hu
  exact (hsF.2 u hu).trans
    (congrArg (F u + ·) (interleave_fiber_card hI0 hu (hJs u) (hCs u)))

end Pigeonhole_Principle.BinaryString
