module

public import Pigeonhole_Principle.CodedPairProductDefinability
public import Pigeonhole_Principle.BalancedSubsetCodes

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem Selection.exists_shrink (hI0 : ModelsISigma 0 M ∅) {h L V l l' : M}
    (hV : Selection h L V l) (hle : ∀ j < h, rowAt l' j ≤ rowAt l j) :
    ∃ W, Selection h L W l' ∧ SelectionRefines h L W V := by
  let K := exp2 (mUnpair1 L)
  have hb : Delta0Definable (fun w : Fin 2 → M ↦ w 1 < exp2 (rowAt L (w 0))) :=
    (Delta0Function.var 1).lt ((Delta0Function.rowAt hI0 (.const L) (.var 0)).exp2)
  have hc : Delta0Definable (fun w : Fin 2 → M ↦
      cardMask (rowAt L (w 0)) (w 1) = rowAt l' (w 0)) :=
    (Delta0Function.card hI0 (.rowAt hI0 (.const L) (.var 0)) (.var 1)).eq
      (.rowAt hI0 (.const l') (.var 0))
  have hs : Delta0Definable (fun w : Fin 3 → M ↦
      bitM (w 1) (w 2) = 1 → bitM (rowAt V (w 0)) (w 2) = 1) :=
    ((Delta0Function.bit hI0 (.var 1) (.var 2)).eq (.const 1)).imp
      ((Delta0Function.bit hI0 (.rowAt hI0 (.const V) (.var 0)) (.var 2)).eq (.const 1))
  have hR : Delta0Definable (fun w : Fin 2 → M ↦
      w 1 < exp2 (rowAt L (w 0)) ∧ cardMask (rowAt L (w 0)) (w 1) = rowAt l' (w 0) ∧
        ∀ x < rowAt L (w 0), bitM (w 1) x = 1 → bitM (rowAt V (w 0)) x = 1) :=
    (hb.and (hc.and (hs.bounded_all_function
      (.rowAt hI0 (.const L) (.var 0))))).congr (fun _ ↦ Iff.rfl)
  obtain ⟨c, _hc, hcs⟩ := hR.exists_seq_code hI0 K h (by
    intro j hj
    obtain ⟨D, hD, hDc, hDs⟩ := BalancedSubset.exists_submask_card hI0
      (rowAt L j) (rowAt V j) (rowAt l' j) (by rw [(hV j hj).2]; exact hle j hj)
    exact ⟨D, lt_of_lt_of_le hD (exp2_mono (rowAt_lt hI0 L j).le), hD, hDc, hDs⟩)
  refine ⟨mPair K c, ?_, ?_⟩
  · intro j hj
    rw [rowAt_pair hI0]
    exact ⟨(hcs j hj).1, (hcs j hj).2.1⟩
  · intro j hj x hx hbit
    rw [rowAt_pair hI0] at hbit
    exact (hcs j hj).2.2 x hx hbit

theorem exists_selection (hI0 : ModelsISigma 0 M ∅) (h L l : M)
    (hle : ∀ j < h, rowAt l j ≤ rowAt L j) :
    ∃ W, Selection h L W l := by
  let K := exp2 (mUnpair1 L)
  have hb : Delta0Definable (fun w : Fin 2 → M ↦ w 1 < exp2 (rowAt L (w 0))) :=
    (Delta0Function.var 1).lt ((Delta0Function.rowAt hI0 (.const L) (.var 0)).exp2)
  have hc : Delta0Definable (fun w : Fin 2 → M ↦
      cardMask (rowAt L (w 0)) (w 1) = rowAt l (w 0)) :=
    (Delta0Function.card hI0 (.rowAt hI0 (.const L) (.var 0)) (.var 1)).eq
      (.rowAt hI0 (.const l) (.var 0))
  obtain ⟨c, _hc, hcs⟩ := (hb.and hc).exists_seq_code hI0 K h (by
    intro j hj
    obtain ⟨A, _hA, hAc, _hAs⟩ := exists_full_mask hI0 (rowAt L j)
    obtain ⟨D, hD, hDc, _hDs⟩ := BalancedSubset.exists_submask_card hI0
      (rowAt L j) A (rowAt l j) (by rw [hAc]; exact hle j hj)
    exact ⟨D, lt_of_lt_of_le hD (exp2_mono (rowAt_lt hI0 L j).le), hD, hDc⟩)
  refine ⟨mPair K c, fun j hj ↦ ?_⟩
  rw [rowAt_pair hI0]
  exact hcs j hj

theorem Selection.exists_canonical_code (hI0 : ModelsISigma 0 M ∅) {h L W l : M}
    (hW : Selection h L W l) :
    ∃ c < exp2 (exp2 (mUnpair1 L) * h),
      (∀ j < h, rowAt (mPair (exp2 (mUnpair1 L)) c) j = rowAt W j) ∧
      Selection h L (mPair (exp2 (mUnpair1 L)) c) l := by
  obtain ⟨c, hc, hcs⟩ :=
    (Delta0Function.rowAt hI0 (.const W) (.var 0)).exists_seq_code hI0
      (exp2 (mUnpair1 L)) h (fun j hj ↦
        lt_of_lt_of_le (hW j hj).1 (exp2_mono (rowAt_lt hI0 L j).le))
  have he (j : M) (hj : j < h) :
      rowAt (mPair (exp2 (mUnpair1 L)) c) j = rowAt W j := by
    rw [rowAt_pair hI0]
    exact hcs j hj
  exact ⟨c, hc, he, fun j hj ↦ by rw [he j hj]; exact hW j hj⟩

end Pigeonhole_Principle
