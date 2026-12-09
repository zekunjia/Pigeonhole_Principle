module

public import Pigeonhole_Principle.CodedStringLists
public import Pigeonhole_Principle.InternalSumsWeights
public import Pigeonhole_Principle.InternalSumsFubini

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

private theorem bit_eq_from_one_iff (hI0 : ModelsISigma 0 M ∅) (A B x y : M)
    (h : bitM A x = 1 ↔ bitM B y = 1) : bitM A x = bitM B y := by
  rcases bitM_eq_zero_or_one hI0 A x with ha | ha <;>
    rcases bitM_eq_zero_or_one hI0 B y with hb | hb <;> simp_all

theorem cardMask_eq_zero_of_no_bits (hI0 : ModelsISigma 0 M ∅) {B A : M}
    (h : ∀ x < B, bitM A x ≠ 1) : cardMask B A = 0 := by
  calc
    cardMask B A = cardMask B 0 := by
      apply cardMask_congr hI0
      intro x hx
      rw [bitM_zero]
      exact (bitM_eq_zero_or_one hI0 A x).resolve_right (h x hx)
    _ = 0 := cardMask_zero hI0 B

theorem cardMask_eq_one_of_unique (hI0 : ModelsISigma 0 M ∅) {B A x : M}
    (hx : x < B) (hAx : bitM A x = 1)
    (hunique : ∀ y < B, bitM A y = 1 → y = x) : cardMask B A = 1 := by
  obtain ⟨c, _hc, hcs⟩ := (Delta0Function.const x : Delta0Function
    (fun _ : Fin 1 → M ↦ x)).exists_seq_code hI0 (x + 1) 1
      (fun _ _ ↦ lt_trans (ExpArith.lt_add_one x) (lt_exp2 (x + 1)))
  have hle : cardMask B A ≤ 1 :=
    cardMask_le_coded_length hI0 B A (x + 1) c 1
      (fun y hy hAy ↦ ⟨0, one_pos, (hcs 0 one_pos).trans (hunique y hy hAy).symm⟩)
  have hpos : 0 < cardMask B A :=
    lt_of_le_of_lt zero_le (cardMask_lt_of_bit hI0 hx hAx)
  exact le_antisymm hle (by simpa only [zero_add] using add_one_le_iff.mpr hpos)

theorem exists_dyadicList_sum (hI0 : ModelsISigma 0 M ∅) (K c k L : M) :
    ∃ F : M → M, Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) ∧
      IsInternalSum k (fun h ↦ exp2 (subM L (length (seqAt K c h)))) F := by
  let f : (Fin 1 → M) → M := fun v ↦ exp2 (subM L (length (seqAt K c (v 0))))
  have hf : Delta0Function f :=
    ((Delta0Function.const L).subM
      (.unpairLeft hI0 (.seq hI0 (.const K) (.const c) (.var 0)))).exp2
  let S := InternalSumFamily.ofBound hI0 hf k (L + 1)
    (fun _ _ _ ↦ lt_of_le_of_lt (exp2_mono (subM_le _ _))
      (exp2_strictMono (ExpArith.lt_add_one L)))
  refine ⟨fun x ↦ S.sum ![x], ?_, ?_⟩
  · exact S.definable.congr fun v ↦ congrArg S.sum (by ext i; fin_cases i; rfl)
  · simpa only [Matrix.Fin.snoc_vecEmpty, f, Matrix.cons_val_zero] using S.spec ![]

theorem listCover_card_eq_sum (hI0 : ModelsISigma 0 M ∅) {K c k L A : M}
    (hlist : IsPrefixFreeList K c k) (hL : ListLengthBound K c k L)
    (hA : IsListCoverMask K c k L A) {F : M → M}
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hFsum : IsInternalSum k (fun h ↦ exp2 (subM L (length (seqAt K c h)))) F) :
    cardMask (exp2 L) A = F k := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      Prefix (seqAt K c (v 0)) (mk L (v 1))) :=
    (prefix_definable hI0).comp
      ![fun v ↦ seqAt K c (v 0), fun v ↦ mk L (v 1)]
      (by intro i; fin_cases i
          · exact .seq hI0 (.const K) (.const c) (.var 0)
          · exact .pair hI0 (.const L) (.var 1))
  obtain ⟨J, hJ, hJb, hJs⟩ := hp.exists_bitmask_function hI0 (exp2 L)
  have hbits (h u : M) (hu : u < exp2 L) :
      bitM (J ![h]) u = 1 ↔ Prefix (seqAt K c h) (mk L u) := by
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hJs ![h] u hu
  have hJ0 : Delta0Function (fun v : Fin 2 → M ↦ J ![v 0]) := by
    exact (hJ.comp ![fun v : Fin 2 → M ↦ v 0]
      (by intro i; fin_cases i; exact .var 0)).congr
        (fun v ↦ congrArg J (by ext i; fin_cases i; rfl))
  let f : (Fin 2 → M) → M := fun v ↦ bitM (J ![v 0]) (v 1)
  have hf : Delta0Function f := .bit hI0 hJ0 (.var 1)
  have hsmall (v : Fin 2 → M) : f v < exp2 (1 : M) :=
    lt_of_le_of_lt (bitM_le_one hI0 _ _) (lt_exp2 1)
  let R := InternalSumFamily.ofBound hI0 hf (exp2 L) 1
    (fun v u _ ↦ hsmall (Fin.snoc v u))
  let C : InternalSumFamily k (fun v : Fin 2 → M ↦ f ![v 1, v 0]) :=
    InternalSumFamily.ofBound hI0 (hf.binary_comp (.var 1) (.var 0)) k 1
      (by
        intro v h _
        exact lt_of_le_of_lt (bitM_le_one hI0 _ _) (lt_exp2 (1 : M)))
  have hR (h : M) (hh : h < k) :
      R.sum ![h, exp2 L] = exp2 (subM L (length (seqAt K c h))) := by
    have hrow : IsLevelCylinderMask (seqAt K c h) L (J ![h]) :=
      ⟨hJb ![h], hbits h⟩
    calc R.sum ![h, exp2 L] = cardMask (exp2 L) (J ![h]) :=
        IsInternalSum.congr hI0 (F := fun x ↦ R.sum ![h, x])
          (G := fun x ↦ cardMask x (J ![h])) (R.definable.binary_comp (.const h) (.var 0))
          (.card hI0 (.var 0) (.const (J ![h]))) (R.spec_binary h)
          (IsInternalSum.card hI0 (exp2 L) (J ![h])) (fun _ _ ↦ rfl) _ le_rfl
      _ = _ := levelCylinder_card hI0 (hlist.1.2 h hh) (hL h hh) hrow
  have hC (u : M) (hu : u < exp2 L) : C.sum ![u, k] = bitM A u := by
    have hcol : Delta0Definable (fun v : Fin 1 → M ↦ bitM (J ![v 0]) u = 1) :=
      ((hf.binary_comp (.var 0) (.const u)).eq (.const 1))
    obtain ⟨E, _hE, hEs⟩ := hcol.exists_bitmask hI0 k
    have hEbit (h : M) (hh : h < k) : bitM E h = 1 ↔ Prefix (seqAt K c h) (mk L u) :=
      (hEs h hh).trans (hbits h u hu)
    have heq : C.sum ![u, k] = cardMask k E := by
      apply IsInternalSum.congr hI0 (F := fun x ↦ C.sum ![u, x])
        (G := fun x ↦ cardMask x E) (C.definable.binary_comp (.const u) (.var 0))
        (.card hI0 (.var 0) (.const E)) (C.spec_binary u) (IsInternalSum.card hI0 k E) ?_ _ le_rfl
      intro h hh
      exact bit_eq_from_one_iff hI0 (J ![h]) E u h (hEs h hh).symm
    rw [heq]
    rcases bitM_eq_zero_or_one hI0 A u with hzero | hone
    · rw [hzero]
      exact cardMask_eq_zero_of_no_bits hI0 (fun h hh hEh ↦
        zero_ne_one (hzero.symm.trans ((hA.2 u hu).mpr ⟨h, hh, (hEbit h hh).mp hEh⟩)))
    · rw [hone]
      obtain ⟨h, hh, hpre⟩ := (hA.2 u hu).mp hone
      exact cardMask_eq_one_of_unique hI0 hh ((hEbit h hh).mpr hpre)
        (fun j hj hEj ↦ hlist.unique_cover hj hh ((hEbit j hj).mp hEj) hpre)
  let U := R.rowTotals hI0 k
  let V := C.rowTotals hI0 (exp2 L)
  have hUV : U.sum ![k] = V.sum ![exp2 L] :=
    internal_sum_fubini hI0 R C U.definable_unary V.definable_unary U.spec_unary V.spec_unary
  have hUF : U.sum ![k] = F k :=
    IsInternalSum.congr hI0 U.definable_unary hF U.spec_unary hFsum hR k le_rfl
  have hVA : V.sum ![exp2 L] = cardMask (exp2 L) A :=
    IsInternalSum.congr hI0 (F := fun x ↦ V.sum ![x]) (G := fun x ↦ cardMask x A)
      V.definable_unary (.card hI0 (.var 0) (.const A))
      V.spec_unary (IsInternalSum.card hI0 (exp2 L) A) hC _ le_rfl
  exact hVA.symm.trans (hUV.symm.trans hUF)

end Pigeonhole_Principle.BinaryString
