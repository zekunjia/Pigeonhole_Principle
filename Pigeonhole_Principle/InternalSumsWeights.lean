module

public import Pigeonhole_Principle.InternalSumsFubini

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem InternalSumFamily.spec_unary {B : M} {f : (Fin 1 → M) → M}
    (F : InternalSumFamily B f) :
    IsInternalSum B (fun x ↦ f ![x]) (fun x ↦ F.sum ![x]) := by
  have hv (x : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) x = ![x] := by
    ext j
    fin_cases j
    rfl
  simpa only [hv] using F.spec Fin.elim0

theorem InternalSumFamily.definable_unary {B : M} {f : (Fin 1 → M) → M}
    (F : InternalSumFamily B f) :
    Delta0Function (fun v : Fin 1 → M ↦ F.sum ![v 0]) := by
  refine F.definable.congr (fun v ↦ ?_)
  congr 1
  ext j
  fin_cases j
  rfl

def InternalSumFamily.ofBinary {B : M} {f F : (Fin 2 → M) → M}
    (hF : Delta0Function F) (C : M) (hbound : ∀ v, F v ≤ C)
    (hs : ∀ i : M, IsInternalSum B (fun x ↦ f ![i, x]) (fun x ↦ F ![i, x])) :
    InternalSumFamily B f := by
  refine ⟨F, hF, C, hbound, fun v ↦ ?_⟩
  have hv (x : M) : Fin.snoc v x = ![v 0, x] := by
    ext j
    fin_cases j <;> rfl
  simpa only [hv] using hs (v 0)

noncomputable def InternalSumFamily.masked (hI0 : ModelsISigma 0 M ∅)
    {f : (Fin 2 → M) → M} (hf : Delta0Function f) (B A K : M)
    (hb : ∀ v, f v < exp2 K) :
    InternalSumFamily B (fun v : Fin 2 → M ↦ bitM A (v 1) * f v) :=
  InternalSumFamily.ofBound hI0
    ((Delta0Function.bit hI0 (.const A) (.var 1)).mul hf) B K
    (fun v x _ ↦ by
      change bitM A x * f (Fin.snoc v x) < exp2 K
      exact lt_of_le_of_lt
        (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
          (bitM_le_one hI0 A x) (zero_le : (0 : M) ≤ f (Fin.snoc v x))))
        (hb (Fin.snoc v x)))

noncomputable def InternalSumFamily.rowTotals (hI0 : ModelsISigma 0 M ∅)
    {B : M} {f : (Fin 2 → M) → M} (R : InternalSumFamily B f) (D : M) :
    InternalSumFamily D (fun v : Fin 1 → M ↦ R.sum ![v 0, B]) :=
  InternalSumFamily.ofBound hI0
    (R.definable.binary_comp (.var 0) (.const B)) D (R.bound + 1)
    (fun _ i _ ↦ lt_of_le_of_lt (R.le_bound ![i, B])
      (lt_trans (ExpArith.lt_add_one R.bound) (ExpArith.lt_exp2 (R.bound + 1))))

theorem exists_matrix_weight (hI0 : ModelsISigma 0 M ∅)
    (B A D : M) {f : (Fin 2 → M) → M}
    (C : InternalSumFamily D (fun v : Fin 2 → M ↦ f ![v 1, v 0])) :
    ∃ μ : CodedWeight B A, ∀ x < B, μ.value x = C.sum ![x, D] := by
  have hvalue : Delta0Function (fun v : Fin 1 → M ↦ C.sum ![v 0, D]) :=
    C.definable.binary_comp (.var 0) (.const D)
  obtain ⟨c, hc, hcs⟩ := hvalue.exists_seq_code hI0 (C.bound + 1) B
    (fun x _ ↦ lt_of_le_of_lt (C.le_bound ![x, D])
      (lt_trans (ExpArith.lt_add_one C.bound) (ExpArith.lt_exp2 (C.bound + 1))))
  exact ⟨CodedWeight.ofRow hI0 B A (C.bound + 1) c hc, hcs⟩

theorem matrix_weight_norm (hI0 : ModelsISigma 0 M ∅)
    {B A D : M} {f : (Fin 2 → M) → M}
    (R : InternalSumFamily B (fun v : Fin 2 → M ↦ bitM A (v 1) * f v))
    (C : InternalSumFamily D (fun v : Fin 2 → M ↦ f ![v 1, v 0]))
    (μ : CodedWeight B A) (hμ : ∀ x < B, μ.value x = C.sum ![x, D])
    {F : M → M} (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hsF : IsInternalSum D (fun i ↦ R.sum ![i, B]) F) : F D = μ.norm := by
  let Cmask : InternalSumFamily D
      (fun v : Fin 2 → M ↦ bitM A (v 0) * f ![v 1, v 0]) :=
    InternalSumFamily.ofBinary
      ((Delta0Function.bit hI0 (.const A) (.var 0)).mul C.definable)
      C.bound
      (fun v ↦ le_trans
        (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
          (bitM_le_one hI0 A (v 0)) (zero_le : (0 : M) ≤ C.sum v)))
        (C.le_bound v))
      (fun x ↦ (C.spec_binary x).mul_left (bitM A x))
  obtain ⟨K, c, hc, hnorm⟩ := μ.exists_sum_trace hI0
  have hG : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (v 0)) :=
    Delta0Function.seq hI0 (.const K) (.const c) (.var 0)
  have hsG : IsInternalSum B (fun x ↦ Cmask.sum ![x, D]) (seqAt K c) := by
    refine ⟨hc.2.1, fun x hx ↦ ?_⟩
    change seqAt K c (x + 1) = seqAt K c x + bitM A x * C.sum ![x, D]
    rw [hc.2.2 x hx, hμ x hx]
  exact (internal_sum_fubini hI0 R Cmask hF hG hsF hsG).trans hnorm

theorem scaled_row_sum_eq (hI0 : ModelsISigma 0 M ∅)
    {B A : M} {f : (Fin 2 → M) → M} (c : M → M)
    (R : InternalSumFamily B (fun v : Fin 2 → M ↦ bitM A (v 1) * f v))
    (T : InternalSumFamily B
      (fun v : Fin 2 → M ↦ bitM A (v 1) * (c (v 0) * f v))) (i : M) :
    T.sum ![i, B] = c i * R.sum ![i, B] := by
  have hR : Delta0Function (fun v : Fin 1 → M ↦ R.sum ![i, v 0]) :=
    R.definable.binary_comp (.const i) (.var 0)
  have hT : Delta0Function (fun v : Fin 1 → M ↦ T.sum ![i, v 0]) :=
    T.definable.binary_comp (.const i) (.var 0)
  refine IsInternalSum.congr hI0
    (F := fun x ↦ T.sum ![i, x]) (G := fun x ↦ c i * R.sum ![i, x])
    hT ((Delta0Function.const (c i)).mul hR)
    (T.spec_binary i) ((R.spec_binary i).mul_left (c i)) ?_ B le_rfl
  intro x _
  change bitM A x * (c i * f ![i, x]) = c i * (bitM A x * f ![i, x])
  ac_rfl

end Pigeonhole_Principle
