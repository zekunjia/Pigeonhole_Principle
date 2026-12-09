module

public import Pigeonhole_Principle.CodedPairProductRows

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_pairProduct_tail (hI0 : ModelsISigma 0 M ∅) (h L L' : M)
    (hL : ∀ j < h, rowAt L' (j + 1) = rowAt L j) :
    ∃ f : (Fin 1 → M) → M, Delta0Function f ∧
      (∀ v, f v < pairProductBound h L) ∧
      ∀ π : M, PairProduct (h + 1) L' π →
        PairProduct h L (f ![π]) ∧
        ∀ j < h, pairProductEntry L (f ![π]) j = pairProductEntry L' π (j + 1) := by
  classical
  let val : (Fin 2 → M) → M := fun v ↦ pairProductEntry L' (v 0) (v 1 + 1)
  have hval : Delta0Function val := .pairProductEntry hI0 (.const L') (.var 0)
    ((Delta0Function.var 1).add (.const 1))
  let digit : (Fin 2 → M) → M := fun v ↦
    if val v < exp2 (pairProductDigitWidth L) then val v else 0
  have hdigit : Delta0Function digit := .ite (hval.lt (.const _)) hval (.const 0)
  obtain ⟨f, hf, hfb, hfs⟩ := hdigit.exists_tabulation hI0
    (pairProductDigitWidth L) h (fun v j _ ↦ by
      dsimp only [digit]
      split_ifs with hv
      · exact hv
      · exact exp2_pos _)
  refine ⟨f, hf, hfb, fun π hπ ↦ ?_⟩
  have htail : ∀ j < h,
      pairProductEntry L (f ![π]) j = pairProductEntry L' π (j + 1) := by
    intro j hj
    have hd := hfs ![π] j hj
    have hp := hπ.2 (j + 1) (add_lt_add_left hj 1)
    rw [hL j hj] at hp
    have hv := lt_trans hp.2 (rowAt_lt hI0 L j)
    have hu := lt_trans hp.1 hv
    have hbound := mPair_lt_pairIndexBound hI0 hu.le hv.le
    rw [mPair_mUnpair hI0] at hbound
    have hpb : pairProductEntry L' π (j + 1) < exp2 (pairProductDigitWidth L) :=
      lt_trans hbound (lt_exp2 _)
    dsimp only [pairProductEntry] at hpb
    simpa [pairProductEntry, digit, val, Fin.snoc, hpb] using hd
  refine ⟨⟨hfb _, fun j hj ↦ ?_⟩, htail⟩
  rw [htail j hj]
  have hp := hπ.2 (j + 1) (add_lt_add_left hj 1)
  simpa only [hL j hj] using hp

theorem pairProduct_ext (hI0 : ModelsISigma 0 M ∅) {h L π π' : M}
    (hπ : π < pairProductBound h L) (hπ' : π' < pairProductBound h L)
    (heq : ∀ j < h, pairProductEntry L π j = pairProductEntry L π' j) : π = π' :=
  seqAt_ext hI0 hπ hπ' heq

theorem SelectedPairProduct.of_cons {h L L' W W' q π π' : M}
    (hπ : SelectedPairProduct h L W π) (hπ' : PairProduct (h + 1) L' π')
    (hW : ∀ j < h, rowAt W' (j + 1) = rowAt W j)
    (hzero : pairProductEntry L' π' 0 = q)
    (htail : ∀ j < h, pairProductEntry L' π' (j + 1) = pairProductEntry L π j)
    (hq : bitM (rowAt W' 0) (mUnpair1 q) = 1 ∧
      bitM (rowAt W' 0) (mUnpair2 q) = 1) :
    SelectedPairProduct (h + 1) L' W' π' := by
  refine ⟨hπ', fun j hj ↦ ?_⟩
  by_cases hj0 : j = 0
  · subst j
    rwa [hzero]
  · have hjpos : 0 < j := lt_of_le_of_ne zero_le (Ne.symm hj0)
    have hjone : 1 ≤ j := by simpa only [zero_add] using add_one_le_iff.mpr hjpos
    have hpj : subM j 1 + 1 = j := subM_add_cancel hjone
    have hpjh : subM j 1 < h := by
      have hc : subM j 1 + 1 < h + 1 := by rw [hpj]; exact hj
      exact (add_lt_add_iff_right 1).mp hc
    rw [← hpj, hW _ hpjh, htail _ hpjh]
    exact hπ.2 _ hpjh

theorem SelectedPairProduct.of_tail {h L L' W W' π π' : M}
    (hπ' : SelectedPairProduct (h + 1) L' W' π') (hπ : PairProduct h L π)
    (hW : ∀ j < h, rowAt W' (j + 1) = rowAt W j)
    (htail : ∀ j < h, pairProductEntry L π j = pairProductEntry L' π' (j + 1)) :
    SelectedPairProduct h L W π := by
  refine ⟨hπ, fun j hj ↦ ?_⟩
  have hs := hπ'.2 (j + 1) (add_lt_add_left hj 1)
  rwa [hW j hj, ← htail j hj] at hs

end Pigeonhole_Principle
