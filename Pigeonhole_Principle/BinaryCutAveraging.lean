module

public import Pigeonhole_Principle.BinaryCutBits
public import Pigeonhole_Principle.BinaryCutSums

@[expose] public section

namespace Pigeonhole_Principle.BinaryCut

open ExpArith

variable {M : Type*} [ExpArith M]

private theorem bit_eq_from_one (hI0 : ModelsISigma 0 M ∅) (A B x y : M)
    (h : bitM A x = 1 ↔ bitM B y = 1) : bitM A x = bitM B y := by
  rcases bitM_eq_zero_or_one hI0 A x with ha | ha <;>
    rcases bitM_eq_zero_or_one hI0 B y with hb | hb <;> simp_all

theorem exists_strict_cut (hI0 : ModelsISigma 0 M ∅) (s B A : M)
    (u v : M → M)
    (huDef : Delta0Function (fun w : Fin 1 → M ↦ u (w 0)))
    (hvDef : Delta0Function (fun w : Fin 1 → M ↦ v (w 0)))
    (hends : ∀ p < B, bitM A p = 1 → u p < s ∧ v p < s ∧ u p ≠ v p)
    (hpos : 0 < cardMask B A) :
    ∃ j < exp2 s, ∃ E < exp2 B,
      (∀ p < B, bitM E p = 1 ↔ bitM A p = 1 ∧ bitM j (u p) = bitM j (v p)) ∧
      2 * cardMask B E < cardMask B A := by
  have hu : Delta0Function (fun w : Fin 2 → M ↦ u (w 1)) :=
    huDef.comp ![fun w : Fin 2 → M ↦ w 1]
      (by intro i; fin_cases i; exact .var 1)
  have hv : Delta0Function (fun w : Fin 2 → M ↦ v (w 1)) :=
    hvDef.comp ![fun w : Fin 2 → M ↦ w 1]
      (by intro i; fin_cases i; exact .var 1)
  have hpred : Delta0Definable (fun w : Fin 2 → M ↦
      bitM A (w 1) = 1 ∧ bitM (w 0) (u (w 1)) = bitM (w 0) (v (w 1))) :=
    ((Delta0Function.bit hI0 (.const A) (.var 1)).eq (.const 1)).and
      ((Delta0Function.bit hI0 (.var 0) hu).eq (.bit hI0 (.var 0) hv))
  obtain ⟨H, hH, hHb, hHs⟩ := hpred.exists_bitmask_function hI0 B
  have hbits (j p : M) (hp : p < B) :
      bitM (H ![j]) p = 1 ↔ bitM A p = 1 ∧ bitM j (u p) = bitM j (v p) :=
    hHs ![j] p hp
  have hHj : Delta0Function (fun w : Fin 2 → M ↦ H ![w 0]) := by
    exact (hH.comp ![fun w : Fin 2 → M ↦ w 0]
      (by intro i; fin_cases i; exact .var 0)).congr
      (fun w ↦ congrArg H (by ext i; fin_cases i; rfl))
  let f : (Fin 2 → M) → M := fun w ↦ bitM (H ![w 0]) (w 1)
  have hf : Delta0Function f := .bit hI0 hHj (.var 1)
  have hsmall (w : Fin 2 → M) : f w < exp2 (1 : M) :=
    lt_of_le_of_lt (bitM_le_one hI0 _ _) (lt_exp2 1)
  let D := exp2 s
  let R : InternalSumFamily B f := InternalSumFamily.ofBound hI0 hf B 1
    (fun w p _ ↦ hsmall (Fin.snoc w p))
  let C : InternalSumFamily D (fun w : Fin 2 → M ↦ f ![w 1, w 0]) :=
    InternalSumFamily.ofBound hI0 (hf.binary_comp (.var 1) (.var 0)) D 1
      (fun w j _ ↦ hsmall ![j, w 0])
  have hR (j : M) : R.sum ![j, B] = cardMask B (H ![j]) :=
    IsInternalSum.congr hI0 (F := fun x ↦ R.sum ![j, x])
      (G := fun x ↦ cardMask x (H ![j]))
      (R.definable.binary_comp (.const j) (.var 0))
      (.card hI0 (.var 0) (.const (H ![j]))) (R.spec_binary j)
      (IsInternalSum.card hI0 B (H ![j])) (fun _ _ ↦ rfl) B le_rfl
  have hC (p : M) (hp : p < B) : 2 * C.sum ![p, D] = D * bitM A p := by
    rcases bitM_eq_zero_or_one hI0 A p with hAp | hAp
    · have heq : C.sum ![p, D] = 0 := by
        apply IsInternalSum.congr hI0 (C.definable.binary_comp (.const p) (.var 0))
          (.const 0) (C.spec_binary p) (IsInternalSum.zero D) ?_ D le_rfl
        intro j _
        change bitM (H ![j]) p = 0
        rcases bitM_eq_zero_or_one hI0 (H ![j]) p with h0 | h1
        · exact h0
        · exact (zero_ne_one (hAp.symm.trans ((hbits j p hp).mp h1).1)).elim
      rw [heq, hAp, mul_zero, mul_zero]
    · have hpredp : Delta0Definable (fun w : Fin 1 → M ↦
          bitM (w 0) (u p) = bitM (w 0) (v p)) :=
        (Delta0Function.bit hI0 (.var 0) (.const (u p))).eq
          (.bit hI0 (.var 0) (.const (v p)))
      obtain ⟨T, _hT, hTs⟩ := hpredp.exists_bitmask hI0 D
      have heq : C.sum ![p, D] = cardMask D T := by
        apply IsInternalSum.congr hI0 (F := fun x ↦ C.sum ![p, x])
          (G := fun x ↦ cardMask x T) (C.definable.binary_comp (.const p) (.var 0))
          (.card hI0 (.var 0) (.const T)) (C.spec_binary p)
          (IsInternalSum.card hI0 D T) ?_ D le_rfl
        intro j hj
        apply bit_eq_from_one hI0 (H ![j]) T p j
        exact (hbits j p hp).trans ((and_iff_right hAp).trans (hTs j hj).symm)
      rw [heq, hAp, mul_one]
      exact agreement_card_double hI0 (hends p hp hAp).1 (hends p hp hAp).2.1
        (hends p hp hAp).2.2 hTs
  let F := R.rowTotals hI0 D
  let G := C.rowTotals hI0 B
  have hFub : F.sum ![D] = G.sum ![B] :=
    internal_sum_fubini hI0 R C F.definable_unary G.definable_unary
      F.spec_unary G.spec_unary
  have htotal : 2 * F.sum ![D] = D * cardMask B A := by
    rw [hFub]
    exact IsInternalSum.congr hI0 (F := fun x ↦ 2 * G.sum ![x])
      (G := fun x ↦ D * cardMask x A) ((Delta0Function.const 2).mul G.definable_unary)
      ((Delta0Function.const D).mul (.card hI0 (.var 0) (.const A)))
      (G.spec_unary.mul_left 2) ((IsInternalSum.card hI0 B A).mul_left D) hC B le_rfl
  have hzero : cardMask B (H ![0]) = cardMask B A := by
    apply cardMask_congr hI0 B
    intro p hp
    apply bitM_eq_of_one_iff hI0
    rw [hbits 0 p hp]
    simp only [bitM_zero, and_true]
  have hex : ∃ j < D, 2 * cardMask B (H ![j]) < cardMask B A := by
    by_contra hno
    have hle : ∀ j < D, cardMask B A ≤ 2 * R.sum ![j, B] := by
      intro j hj
      rw [hR j]
      exact le_of_not_gt (fun hjgood ↦ hno ⟨j, hj, hjgood⟩)
    have hfirst : cardMask B A < 2 * R.sum ![0, B] := by
      rw [hR 0, hzero, two_mul]
      exact lt_add_of_pos_right _ hpos
    have hstrict := internal_sum_lt_of_first hI0 (exp2_pos s)
      (F := fun x ↦ x * cardMask B A) (G := fun x ↦ 2 * F.sum ![x])
      ((Delta0Function.var 0).mul (.const (cardMask B A)))
      ((Delta0Function.const 2).mul F.definable_unary)
      (IsInternalSum.constant D (cardMask B A)) (F.spec_unary.mul_left 2) hle hfirst
    rw [htotal] at hstrict
    exact lt_irrefl _ hstrict
  obtain ⟨j, hj, hsmall⟩ := hex
  exact ⟨j, hj, H ![j], hHb ![j], hbits j, hsmall⟩

end Pigeonhole_Principle.BinaryCut
