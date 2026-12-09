module

public import Pigeonhole_Principle.InternalSumsWeights
public import Pigeonhole_Principle.CodedStringLists
public import Pigeonhole_Principle.CodedUltrapowerBoundedLos

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_incidence_columns (hI0 : ModelsISigma 0 M ∅)
    (I W : M) (G : M → M) (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0))) :
    ∃ C : M → M, Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      (∀ l, C l < exp2 I) ∧
      ∀ l i, i < I → bitM (C l) i = bitM W i * bitM (G i) l := by
  have hg : Delta0Function (fun v : Fin 2 → M ↦ G (v 1)) :=
    hG.onVar 1
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      bitM W (v 1) = 1 ∧ bitM (G (v 1)) (v 0) = 1) :=
    ((Delta0Function.bit hI0 (.const W) (.var 1)).eq (.const 1)).and
      ((Delta0Function.bit hI0 hg (.var 0)).eq (.const 1))
  obtain ⟨C, hC, hCb, hCbits⟩ := hp.exists_bitmask_function hI0 I
  refine ⟨fun l ↦ C ![l], ?_, fun l ↦ hCb ![l], ?_⟩
  · exact hC.congr fun v ↦ congrArg C (by ext j; fin_cases j; rfl)
  · intro l i hi
    have hh : bitM (C ![l]) i = 1 ↔ bitM W i = 1 ∧ bitM (G i) l = 1 := by
      simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hCbits ![l] i hi
    rcases bitM_eq_zero_or_one hI0 (C ![l]) i with hC0 | hC1 <;>
      rcases bitM_eq_zero_or_one hI0 W i with hW0 | hW1 <;>
      rcases bitM_eq_zero_or_one hI0 (G i) l with hG0 | hG1 <;> simp_all

theorem majority_label_card_bound (hI0 : ModelsISigma 0 M ∅)
    (I W S m B : M) (G C : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (_hC : Delta0Function (fun v : Fin 1 → M ↦ C (v 0)))
    (hcolumns : ∀ l i, i < I → bitM (C l) i = bitM W i * bitM (G i) l)
    (hW : 0 < cardMask I W)
    (hrows : ∀ i < I, bitM W i = 1 → cardMask S (G i) ≤ m)
    (hbad : ∀ l < S, bitM B l = 1 → cardMask I W ≤ 2 * cardMask I (C l)) :
    cardMask S B ≤ 2 * m := by
  let f : (Fin 2 → M) → M := fun v ↦ bitM W (v 0) * bitM (G (v 0)) (v 1)
  have hf : Delta0Function f :=
    (Delta0Function.bit hI0 (.const W) (.var 0)).mul
      (.bit hI0 (hG.onVar 0) (.var 1))
  have hfsmall (v : Fin 2 → M) : f v < exp2 (1 : M) := by
    apply lt_of_le_of_lt _ (lt_exp2 1)
    calc
      f v ≤ 1 * bitM (G (v 0)) (v 1) :=
        mul_le_mul_of_nonneg_right (bitM_le_one hI0 W (v 0)) zero_le
      _ ≤ 1 := by rw [one_mul]; exact bitM_le_one hI0 (G (v 0)) (v 1)
  let R : InternalSumFamily S f := InternalSumFamily.ofBound hI0 hf S 1
    (fun v l _ ↦ hfsmall (Fin.snoc v l))
  let Csum : InternalSumFamily I (fun v : Fin 2 → M ↦ f ![v 1, v 0]) :=
    InternalSumFamily.ofBound hI0 (hf.binary_comp (.var 1) (.var 0)) I 1
      (fun v i _ ↦ hfsmall ![i, v 0])
  have hR (i : M) : R.sum ![i, S] = bitM W i * cardMask S (G i) := by
    exact IsInternalSum.congr hI0
      (F := fun x ↦ R.sum ![i, x]) (G := fun x ↦ bitM W i * cardMask x (G i))
      (R.definable.binary_comp (.const i) (.var 0))
      ((Delta0Function.const (bitM W i)).mul (.card hI0 (.var 0) (.const (G i))))
      (R.spec_binary i) ((IsInternalSum.card hI0 S (G i)).mul_left (bitM W i))
      (fun _ _ ↦ rfl) S le_rfl
  have hCs (l : M) : Csum.sum ![l, I] = cardMask I (C l) := by
    exact IsInternalSum.congr hI0
      (F := fun x ↦ Csum.sum ![l, x]) (G := fun x ↦ cardMask x (C l))
      (Csum.definable.binary_comp (.const l) (.var 0))
      (.card hI0 (.var 0) (.const (C l)))
      (Csum.spec_binary l) (IsInternalSum.card hI0 I (C l))
      (fun i hi ↦ (hcolumns l i hi).symm) I le_rfl
  let F := R.rowTotals hI0 I
  let H := Csum.rowTotals hI0 S
  have htotal : F.sum ![I] = H.sum ![S] :=
    internal_sum_fubini hI0 R Csum F.definable_unary H.definable_unary
      F.spec_unary H.spec_unary
  have hupper : F.sum ![I] ≤ m * cardMask I W := by
    apply IsInternalSum.mono hI0
      (F := fun x ↦ F.sum ![x]) (G := fun x ↦ m * cardMask x W) F.definable_unary
      ((Delta0Function.const m).mul (.card hI0 (.var 0) (.const W)))
      F.spec_unary ((IsInternalSum.card hI0 I W).mul_left m) ?_ I le_rfl
    intro i hi
    rw [hR]
    simp only [Matrix.cons_val_zero]
    rcases bitM_eq_zero_or_one hI0 W i with hz | ho
    · simp only [hz, zero_mul, mul_zero, le_refl]
    · simpa only [ho, one_mul, mul_one] using hrows i hi ho
  have hlower : cardMask I W * cardMask S B ≤ 2 * H.sum ![S] := by
    apply IsInternalSum.mono hI0
      (F := fun x ↦ cardMask I W * cardMask x B) (G := fun x ↦ 2 * H.sum ![x])
      ((Delta0Function.const (cardMask I W)).mul (.card hI0 (.var 0) (.const B)))
      ((Delta0Function.const 2).mul H.definable_unary)
      ((IsInternalSum.card hI0 S B).mul_left (cardMask I W))
      (H.spec_unary.mul_left 2) ?_ S le_rfl
    intro l hl
    rw [hCs]
    simp only [Matrix.cons_val_zero]
    rcases bitM_eq_zero_or_one hI0 B l with hz | ho
    · simp only [hz, mul_zero]
      exact zero_le
    · simpa only [ho, mul_one] using hbad l hl ho
  apply (mul_le_mul_iff_right₀ hW).mp
  calc
    cardMask I W * cardMask S B ≤ 2 * H.sum ![S] := hlower
    _ = 2 * F.sum ![I] := by rw [htotal]
    _ ≤ 2 * (m * cardMask I W) := mul_le_mul_of_nonneg_left hupper zero_le
    _ = cardMask I W * (2 * m) := by ring

theorem exists_majority_bad_mask (hI0 : ModelsISigma 0 M ∅)
    (I W S m : M) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hW : 0 < cardMask I W)
    (hrows : ∀ i < I, bitM W i = 1 → cardMask S (G i) ≤ m) :
    ∃ C : M → M, Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      (∀ l, C l < exp2 I) ∧
      (∀ l i, i < I → bitM (C l) i = bitM W i * bitM (G i) l) ∧
      ∃ B < exp2 S, cardMask S B ≤ 2 * m ∧
        ∀ l < S, bitM B l = 1 ↔ cardMask I W < 2 * cardMask I (C l) := by
  obtain ⟨C, hC, hCb, hCbits⟩ := exists_incidence_columns hI0 I W G hG
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      cardMask I W < 2 * cardMask I (C (v 0))) :=
    (Delta0Function.const (cardMask I W)).lt
      ((Delta0Function.const 2).mul (.card hI0 (.const I) hC))
  obtain ⟨B, hB, hBbits⟩ := hp.exists_bitmask hI0 S
  refine ⟨C, hC, hCb, hCbits, B, hB, ?_, hBbits⟩
  exact majority_label_card_bound hI0 I W S m B G C hG hC hCbits hW hrows
    (fun l hl hBl ↦ ((hBbits l hl).mp hBl).le)

end Pigeonhole_Principle.RandomBlock
