module

public import Pigeonhole_Principle.BalancedSubsetCodes
public import Pigeonhole_Principle.BinaryCutSums

@[expose] public section

namespace Pigeonhole_Principle.BalancedSubset

open ExpArith

variable {M : Type*} [ExpArith M]

private theorem bit_eq_of_iff (hI0 : ModelsISigma 0 M ∅) (A B x y : M)
    (h : bitM A x = 1 ↔ bitM B y = 1) : bitM A x = bitM B y := by
  rcases bitM_eq_zero_or_one hI0 A x with ha | ha <;>
    rcases bitM_eq_zero_or_one hI0 B y with hb | hb <;> simp_all

theorem Family.exists_weak_avoid (hI0 : ModelsISigma 0 M ∅) {h : M}
    (F : Family h) (hh : 0 < h) (B A : M) (owner : M → M)
    (ho : Delta0Function (fun w : Fin 1 → M ↦ owner (w 0)))
    (howner : ∀ p < B, bitM A p = 1 → owner p < F.size) :
    ∃ x < 2 * h, ∃ E < exp2 B,
      (∀ p < B, bitM E p = 1 ↔
        bitM A p = 1 ∧ bitM (F.entry (owner p)) x ≠ 1) ∧
      2 * cardMask B E ≤ cardMask B A := by
  have ho' : Delta0Function (fun w : Fin 2 → M ↦ owner (w 1)) :=
    ho.comp ![fun w : Fin 2 → M ↦ w 1]
      (by intro i; fin_cases i; exact .var 1)
  have he' : Delta0Function (fun w : Fin 2 → M ↦ F.entry (owner (w 1))) :=
    (F.entry_definable hI0).comp ![fun w : Fin 2 → M ↦ owner (w 1)]
      (by intro i; fin_cases i; exact ho')
  have hpred : Delta0Definable (fun w : Fin 2 → M ↦
      bitM A (w 1) = 1 ∧ bitM (F.entry (owner (w 1))) (w 0) ≠ 1) :=
    ((Delta0Function.bit hI0 (.const A) (.var 1)).eq (.const 1)).and
      ((Delta0Function.bit hI0 he' (.var 0)).eq (.const 1)).not
  obtain ⟨H, hH, hHb, hHs⟩ := hpred.exists_bitmask_function hI0 B
  have hbits (x p : M) (hp : p < B) : bitM (H ![x]) p = 1 ↔
      bitM A p = 1 ∧ bitM (F.entry (owner p)) x ≠ 1 := hHs ![x] p hp
  have hHx : Delta0Function (fun w : Fin 2 → M ↦ H ![w 0]) := by
    exact (hH.comp ![fun w : Fin 2 → M ↦ w 0]
      (by intro i; fin_cases i; exact .var 0)).congr
      (fun w ↦ congrArg H (by ext i; fin_cases i; rfl))
  let f : (Fin 2 → M) → M := fun w ↦ bitM (H ![w 0]) (w 1)
  have hf : Delta0Function f := .bit hI0 hHx (.var 1)
  have hsmall (w : Fin 2 → M) : f w < exp2 (1 : M) :=
    lt_of_le_of_lt (bitM_le_one hI0 _ _) (lt_exp2 1)
  let D := 2 * h
  let R : InternalSumFamily B f := InternalSumFamily.ofBound hI0 hf B 1
    (fun w p _ ↦ hsmall (Fin.snoc w p))
  let C : InternalSumFamily D (fun w : Fin 2 → M ↦ f ![w 1, w 0]) :=
    InternalSumFamily.ofBound hI0 (hf.binary_comp (.var 1) (.var 0)) D 1
      (fun w x _ ↦ hsmall ![x, w 0])
  have hR (x : M) : R.sum ![x, B] = cardMask B (H ![x]) :=
    IsInternalSum.congr hI0 (F := fun t ↦ R.sum ![x, t])
      (G := fun t ↦ cardMask t (H ![x]))
      (R.definable.binary_comp (.const x) (.var 0))
      (.card hI0 (.var 0) (.const (H ![x]))) (R.spec_binary x)
      (IsInternalSum.card hI0 B (H ![x])) (fun _ _ ↦ rfl) B le_rfl
  have hC (p : M) (hp : p < B) : 2 * C.sum ![p, D] = D * bitM A p := by
    rcases bitM_eq_zero_or_one hI0 A p with hAp | hAp
    · have heq : C.sum ![p, D] = 0 := by
        apply IsInternalSum.congr hI0 (C.definable.binary_comp (.const p) (.var 0))
          (.const 0) (C.spec_binary p) (IsInternalSum.zero D) ?_ D le_rfl
        intro x _
        change bitM (H ![x]) p = 0
        rcases bitM_eq_zero_or_one hI0 (H ![x]) p with h0 | h1
        · exact h0
        · exact (zero_ne_one (hAp.symm.trans ((hbits x p hp).mp h1).1)).elim
      rw [heq, hAp, mul_zero, mul_zero]
    · obtain ⟨T, _hT, hTs, hTc⟩ := exists_complement hI0 D (F.entry (owner p))
      have hbal : cardMask D (F.entry (owner p)) = h := F.entry_card _ (howner p hp hAp)
      have hTc' : cardMask D T = h := by
        apply add_left_cancel (a := h)
        rw [hbal] at hTc
        simpa only [D, two_mul] using hTc
      have heq : C.sum ![p, D] = cardMask D T := by
        apply IsInternalSum.congr hI0 (F := fun t ↦ C.sum ![p, t])
          (G := fun t ↦ cardMask t T) (C.definable.binary_comp (.const p) (.var 0))
          (.card hI0 (.var 0) (.const T)) (C.spec_binary p)
          (IsInternalSum.card hI0 D T) ?_ D le_rfl
        intro x hx
        apply bit_eq_of_iff hI0 (H ![x]) T p x
        exact (hbits x p hp).trans ((and_iff_right hAp).trans (hTs x hx).symm)
      rw [heq, hTc', hAp, mul_one]
  let U := R.rowTotals hI0 D
  let V := C.rowTotals hI0 B
  have hFub : U.sum ![D] = V.sum ![B] :=
    internal_sum_fubini hI0 R C U.definable_unary V.definable_unary
      U.spec_unary V.spec_unary
  have htotal : 2 * U.sum ![D] = D * cardMask B A := by
    rw [hFub]
    exact IsInternalSum.congr hI0 (F := fun t ↦ 2 * V.sum ![t])
      (G := fun t ↦ D * cardMask t A) ((Delta0Function.const 2).mul V.definable_unary)
      ((Delta0Function.const D).mul (.card hI0 (.var 0) (.const A)))
      (V.spec_unary.mul_left 2) ((IsInternalSum.card hI0 B A).mul_left D) hC B le_rfl
  have hDpos : 0 < D := mul_pos ExpArith.two_pos hh
  have hex : ∃ x < D, 2 * cardMask B (H ![x]) ≤ cardMask B A := by
    by_contra hno
    have hstrict : ∀ x < D, cardMask B A < 2 * R.sum ![x, B] := by
      intro x hx
      rw [hR x]
      exact not_le.mp (fun hgood ↦ hno ⟨x, hx, hgood⟩)
    have hsum := BinaryCut.internal_sum_lt_of_first hI0 hDpos
      (F := fun t ↦ t * cardMask B A) (G := fun t ↦ 2 * U.sum ![t])
      ((Delta0Function.var 0).mul (.const (cardMask B A)))
      ((Delta0Function.const 2).mul U.definable_unary)
      (IsInternalSum.constant D (cardMask B A)) (U.spec_unary.mul_left 2)
      (fun x hx ↦ (hstrict x hx).le) (hstrict 0 hDpos)
    rw [htotal] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨x, hx, hle⟩ := hex
  exact ⟨x, hx, H ![x], hHb ![x], hbits x, hle⟩

end Pigeonhole_Principle.BalancedSubset
