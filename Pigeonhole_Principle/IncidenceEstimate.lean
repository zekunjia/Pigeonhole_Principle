module

public import Pigeonhole_Principle.RandomBlockIncidence
public import Pigeonhole_Principle.CylinderCounts

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith
variable {M : Type*} [ExpArith M]

theorem few_bad_columns (h0 : ModelsISigma 0 M ∅) (B N E : M) {r d : M}
    (hB : 0 < B) (hr : 0 < r) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (sparse : (4*r*d)*cardMask B E < B)
    (rows : ∀ i < B, bitM E i = 0 → (4*r*d)*cardMask N (G i) ≤ N) :
    ∃ (C : M → M) (Q : M), (∀ j, C j < exp2 B) ∧
      (∀ j i, i < B → bitM (C j) i = bitM (G i) j) ∧ Q < exp2 N ∧
      (∀ j < N, bitM Q j = 1 ↔ B ≤ r * cardMask B (C j)) ∧
      2*d*cardMask N Q ≤ N := by
  let k := 4*r*d
  obtain ⟨F,_,_,full⟩ := exists_full_mask h0 B
  obtain ⟨C,hC,hCb,hbits⟩ := RandomBlock.exists_incidence_columns h0 B F G hG
  have bits (j i : M) (hi : i < B) : bitM (C j) i = bitM (G i) j := by
    simpa only [full i hi,one_mul] using hbits j i hi
  obtain ⟨Q,hQ,hQb⟩ := ((Delta0Function.const B).le
    ((Delta0Function.const r).mul (.card h0 (.const B) hC))).exists_bitmask h0 N
  refine ⟨C,Q,hCb,bits,hQ,hQb,?_⟩
  let f : (Fin 2 → M) → M := fun v ↦ bitM (G (v 0)) (v 1)
  have hf : Delta0Function f := .bit h0 (hG.onVar 0) (.var 1)
  have hfsmall (v : Fin 2 → M) : f v < exp2 (1:M) :=
    (bitM_le_one h0 ..).trans_lt (lt_exp2 1)
  let R := InternalSumFamily.ofBound h0 hf N 1 (fun v i _ ↦ hfsmall (Fin.snoc v i))
  let V : InternalSumFamily B (fun v : Fin 2 → M ↦ f ![v 1,v 0]) := InternalSumFamily.ofBound h0 (hf.binary_comp (.var 1) (.var 0)) B 1
    (fun _ _ _ ↦ hfsmall _)
  have row (i : M) : R.sum ![i,N] = cardMask N (G i) :=
    IsInternalSum.congr h0 (F := fun x ↦ R.sum ![i,x]) (G := fun x ↦ cardMask x (G i)) (R.definable.binary_comp (.const i) (.var 0))
      (.card h0 (.var 0) (.const (G i))) (R.spec_binary i) (IsInternalSum.card h0 N (G i))
      (fun _ _ ↦ rfl) N le_rfl
  have column (j : M) : V.sum ![j,B] = cardMask B (C j) :=
    IsInternalSum.congr h0 (F := fun x ↦ V.sum ![j,x]) (G := fun x ↦ cardMask x (C j)) (V.definable.binary_comp (.const j) (.var 0))
      (.card h0 (.var 0) (.const (C j))) (V.spec_binary j) (IsInternalSum.card h0 B (C j))
      (fun i hi ↦ (bits j i hi).symm) B le_rfl
  let U := R.rowTotals h0 B
  let W := V.rowTotals h0 N
  have swap : U.sum ![B] = W.sum ![N] :=
    internal_sum_fubini h0 R V U.definable_unary W.definable_unary U.spec_unary W.spec_unary
  have upper : k*U.sum ![B] ≤ B*N + (k*N)*cardMask B E := by
    apply IsInternalSum.mono h0
      (F := fun x ↦ k*U.sum ![x]) (G := fun x ↦ x*N+(k*N)*cardMask x E)
      ((Delta0Function.const k).mul U.definable_unary)
      (((Delta0Function.var 0).mul (.const N)).add
        ((Delta0Function.const (k*N)).mul (.card h0 (.var 0) (.const E))))
      (U.spec_unary.mul_left k)
      ((IsInternalSum.constant B N).add ((IsInternalSum.card h0 B E).mul_left (k*N))) ?_ B le_rfl
    intro i hi
    simp only [Matrix.cons_val_zero,row]
    rcases bitM_eq_zero_or_one h0 E i with z|o
    · simpa only [z,mul_zero,add_zero] using rows i hi z
    · rw [o,mul_one]
      exact (mul_le_mul_of_nonneg_left (cardMask_le h0 _ _) zero_le).trans le_add_self
  have lower : B*cardMask N Q ≤ r*W.sum ![N] := by
    apply IsInternalSum.mono h0
      (F := fun x ↦ B*cardMask x Q) (G := fun x ↦ r*W.sum ![x])
      ((Delta0Function.const B).mul (.card h0 (.var 0) (.const Q)))
      ((Delta0Function.const r).mul W.definable_unary)
      ((IsInternalSum.card h0 N Q).mul_left B) (W.spec_unary.mul_left r) ?_ N le_rfl
    intro j hj
    simp only [Matrix.cons_val_zero,column]
    rcases bitM_eq_zero_or_one h0 Q j with z|o
    · simp only [z,mul_zero]; exact zero_le
    · simpa only [o,mul_one] using (show B ≤ r*cardMask B (C j) from (hQb j hj).mp o)
  have total : k*U.sum ![B] ≤ 2*(B*N) := calc
    _ ≤ _ := upper
    _ = B*N + (k*cardMask B E)*N := by ring
    _ ≤ B*N + B*N := add_le_add_right (mul_le_mul_of_nonneg_right sparse.le zero_le) _
    _ = _ := (two_mul _).symm
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos (by norm_num : 0 < (2:M)) hr) hB)).mp
  calc (2*r*B)*(2*d*cardMask N Q) = k*(B*cardMask N Q) := by dsimp [k]; ring
       _ ≤ k*(r*W.sum ![N]) := mul_le_mul_of_nonneg_left lower zero_le
       _ = r*(k*U.sum ![B]) := by rw [swap]; ring
       _ ≤ r*(2*(B*N)) := mul_le_mul_of_nonneg_left total zero_le
       _ = _ := by ring

end Pigeonhole_Principle.HalfMeasureTrees
