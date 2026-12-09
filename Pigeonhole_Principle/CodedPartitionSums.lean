module

public import Pigeonhole_Principle.BinaryCylinderSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_partition_card_sum (hI0 : ModelsISigma 0 M ∅)
    (B D A : M) (J : M → M)
    (hJ : Delta0Function (fun v : Fin 1 → M ↦ J (v 0)))
    (hcover : ∀ x < B, bitM A x = 1 ↔ ∃ e < D, bitM (J e) x = 1)
    (hunique : ∀ e < D, ∀ e' < D, ∀ x < B,
      bitM (J e) x = 1 → bitM (J e') x = 1 → e = e') :
    ∃ F : M → M, Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) ∧
      IsInternalSum D (fun e ↦ cardMask B (J e)) F ∧ F D = cardMask B A := by
  have hJ0 : Delta0Function (fun v : Fin 2 → M ↦ J (v 0)) := by
    exact (hJ.comp ![fun v : Fin 2 → M ↦ v 0]
      (by intro i; fin_cases i; exact .var 0)).congr (fun _ ↦ rfl)
  let f : (Fin 2 → M) → M := fun v ↦ bitM (J (v 0)) (v 1)
  have hf : Delta0Function f := .bit hI0 hJ0 (.var 1)
  let R := InternalSumFamily.ofBound hI0 hf B 1
    (fun v x _ ↦ lt_of_le_of_lt (bitM_le_one hI0 _ _) (lt_exp2 (1 : M)))
  let C : InternalSumFamily D (fun v : Fin 2 → M ↦ f ![v 1, v 0]) :=
    InternalSumFamily.ofBound hI0 (hf.binary_comp (.var 1) (.var 0)) D 1
      (fun v e _ ↦ lt_of_le_of_lt (bitM_le_one hI0 _ _) (lt_exp2 (1 : M)))
  have hR (e : M) : R.sum ![e, B] = cardMask B (J e) :=
    IsInternalSum.congr hI0 (F := fun x ↦ R.sum ![e, x])
      (G := fun x ↦ cardMask x (J e)) (R.definable.binary_comp (.const e) (.var 0))
      (.card hI0 (.var 0) (.const (J e))) (R.spec_binary e)
      (IsInternalSum.card hI0 B (J e)) (fun _ _ ↦ rfl) B le_rfl
  have hC (x : M) (hx : x < B) : C.sum ![x, D] = bitM A x := by
    have hcol : Delta0Definable (fun v : Fin 1 → M ↦ bitM (J (v 0)) x = 1) :=
      (Delta0Function.bit hI0 hJ (.const x)).eq (.const 1)
    obtain ⟨H, _hH, hbits⟩ := hcol.exists_bitmask hI0 D
    have heq : C.sum ![x, D] = cardMask D H := by
      apply IsInternalSum.congr hI0 (F := fun e ↦ C.sum ![x, e])
        (G := fun e ↦ cardMask e H) (C.definable.binary_comp (.const x) (.var 0))
        (.card hI0 (.var 0) (.const H)) (C.spec_binary x) (IsInternalSum.card hI0 D H) ?_ D le_rfl
      intro e he
      have hiff : bitM (J e) x = 1 ↔ bitM H e = 1 := (hbits e he).symm
      change bitM (J e) x = bitM H e
      rcases bitM_eq_zero_or_one hI0 (J e) x with ha | ha <;>
        rcases bitM_eq_zero_or_one hI0 H e with hb | hb
      · exact ha.trans hb.symm
      · exact (zero_ne_one (ha.symm.trans (hiff.mpr hb))).elim
      · exact (zero_ne_one (hb.symm.trans (hiff.mp ha))).elim
      · exact ha.trans hb.symm
    rw [heq]
    rcases bitM_eq_zero_or_one hI0 A x with hzero | hone
    · rw [hzero]
      apply BinaryString.cardMask_eq_zero_of_no_bits hI0
      intro e he hHe
      have hJe : bitM (J e) x = 1 := (hbits e he).mp hHe
      exact zero_ne_one (hzero.symm.trans ((hcover x hx).mpr ⟨e, he, hJe⟩))
    · rw [hone]
      obtain ⟨e, he, hJe⟩ := (hcover x hx).mp hone
      apply BinaryString.cardMask_eq_one_of_unique hI0 he ((hbits e he).mpr hJe)
      intro e' he' hHe'
      exact hunique e' he' e he x hx ((hbits e' he').mp hHe') hJe
  let U := R.rowTotals hI0 D
  let V := C.rowTotals hI0 B
  have hUV : U.sum ![D] = V.sum ![B] :=
    internal_sum_fubini hI0 R C U.definable_unary V.definable_unary U.spec_unary V.spec_unary
  have hVA : V.sum ![B] = cardMask B A :=
    IsInternalSum.congr hI0 (F := fun x ↦ V.sum ![x]) (G := fun x ↦ cardMask x A)
      V.definable_unary (.card hI0 (.var 0) (.const A))
      V.spec_unary (IsInternalSum.card hI0 B A) hC B le_rfl
  refine ⟨fun e ↦ U.sum ![e], U.definable_unary, ?_, hUV.trans hVA⟩
  refine ⟨U.spec_unary.1, fun e he ↦ ?_⟩
  change U.sum ![e + 1] = U.sum ![e] + cardMask B (J e)
  have hs := U.spec_unary.2 e he
  change U.sum ![e + 1] = U.sum ![e] + R.sum ![e, B] at hs
  rwa [hR] at hs

end Pigeonhole_Principle
