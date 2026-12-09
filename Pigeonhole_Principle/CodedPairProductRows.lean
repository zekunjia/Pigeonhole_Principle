module

public import Pigeonhole_Principle.CodedPairProductDefinability
public import Pigeonhole_Principle.FunctionTabulation
public import Pigeonhole_Principle.CodedUltrapowerRows

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_row_tail (hI0 : ModelsISigma 0 M ∅) (h R : M) :
    ∃ T : M, ∀ j < h, rowAt T j = rowAt R (j + 1) := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦ rowAt R (v 0 + 1)) :=
    .rowAt hI0 (.const R) ((Delta0Function.var 0).add (.const 1))
  exact exists_row_code hI0 hf h (mUnpair1 R) (fun j _ ↦ rowAt_lt hI0 R (j + 1))

theorem exists_row_cons (hI0 : ModelsISigma 0 M ∅) (h R x : M) :
    ∃ T : M, rowAt T 0 = x ∧ ∀ j < h, rowAt T (j + 1) = rowAt R j := by
  classical
  let f : (Fin 1 → M) → M := fun v ↦ if v 0 = 0 then x else rowAt R (subM (v 0) 1)
  have hf : Delta0Function f := .ite ((Delta0Function.var 0).eq (.const 0)) (.const x)
    (.rowAt hI0 (.const R) ((Delta0Function.var 0).subM (.const 1)))
  let K : M := R + x + 1
  have hRK : mUnpair1 R ≤ K := (mUnpair1_le hI0 R).trans (le_self_add.trans le_self_add)
  have hxK : x < exp2 K := lt_of_le_of_lt (le_add_self.trans le_self_add) (lt_exp2 K)
  obtain ⟨T, hT⟩ := exists_row_code hI0 hf (h + 1) K (fun j _ ↦ by
    by_cases hj : j = 0
    · simpa [f, hj] using hxK
    · simpa [f, hj] using
        lt_of_lt_of_le (rowAt_lt hI0 R (subM j 1)) (exp2_mono hRK))
  refine ⟨T, ?_, fun j hj ↦ ?_⟩
  · simpa [f] using
      hT 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one h))
  · have hj0 : j + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one j))
    simpa [f, hj0] using hT (j + 1) (add_lt_add_left hj 1)

theorem Selection.tail (hI0 : ModelsISigma 0 M ∅) {h L L' l l' W : M}
    (hL : ∀ j < h, rowAt L' (j + 1) = rowAt L j)
    (hl : ∀ j < h, rowAt l' (j + 1) = rowAt l j)
    (hW : Selection (h + 1) L' W l') :
    ∃ T : M, Selection h L T l ∧ ∀ j < h, rowAt T j = rowAt W (j + 1) := by
  obtain ⟨T, hT⟩ := exists_row_tail hI0 h W
  refine ⟨T, fun j hj ↦ ?_, hT⟩
  have hw := hW (j + 1) (add_lt_add_left hj 1)
  simpa only [hL j hj, hl j hj, hT j hj] using hw

theorem PairProduct.entry_lt (hI0 : ModelsISigma 0 M ∅) {h L π j : M}
    (hπ : PairProduct h L π) (hj : j < h) :
    pairProductEntry L π j < pairProductDigitWidth L := by
  have hp := hπ.2 j hj
  have hv := lt_trans hp.2 (rowAt_lt hI0 L j)
  have hu := lt_trans hp.1 hv
  have hpair := mPair_lt_pairIndexBound hI0 hu.le hv.le
  simpa only [mPair_mUnpair hI0, pairProductDigitWidth] using hpair

private theorem pairProductEntry_lt_of_shape (hI0 : ModelsISigma 0 M ∅)
    {L' q j : M} (hq : mUnpair1 q < mUnpair2 q)
    (hb : mUnpair2 q < rowAt L' j) : q < exp2 (pairProductDigitWidth L') := by
  have hv := lt_trans hb (rowAt_lt hI0 L' j)
  have hu := lt_trans hq hv
  have hp := mPair_lt_pairIndexBound hI0 hu.le hv.le
  rw [mPair_mUnpair hI0] at hp
  exact lt_trans hp (lt_exp2 (pairProductDigitWidth L'))

theorem exists_pairProduct_cons (hI0 : ModelsISigma 0 M ∅) (h L L' : M)
    (hL : ∀ j < h, rowAt L' (j + 1) = rowAt L j) :
    ∃ f : (Fin 2 → M) → M, Delta0Function f ∧
      (∀ v, f v < pairProductBound (h + 1) L') ∧
      ∀ q π : M, mUnpair1 q < mUnpair2 q → mUnpair2 q < rowAt L' 0 →
        PairProduct h L π →
        PairProduct (h + 1) L' (f ![q, π]) ∧
        pairProductEntry L' (f ![q, π]) 0 = q ∧
        ∀ j < h, pairProductEntry L' (f ![q, π]) (j + 1) = pairProductEntry L π j := by
  classical
  let val : (Fin 3 → M) → M := fun v ↦
    if v 2 = 0 then v 0 else pairProductEntry L (v 1) (subM (v 2) 1)
  have hval : Delta0Function val :=
    .ite ((Delta0Function.var 2).eq (.const 0)) (.var 0)
      (.pairProductEntry hI0 (.const L) (.var 1) ((Delta0Function.var 2).subM (.const 1)))
  let digit : (Fin 3 → M) → M := fun v ↦
    if val v < exp2 (pairProductDigitWidth L') then val v else 0
  have hdigit : Delta0Function digit :=
    .ite (hval.lt (.const _)) hval (.const 0)
  obtain ⟨f, hf, hfb, hfs⟩ := hdigit.exists_tabulation hI0
    (pairProductDigitWidth L') (h + 1) (fun v j _ ↦ by
      dsimp only [digit]
      split_ifs with hv
      · exact hv
      · exact exp2_pos _)
  refine ⟨f, hf, hfb, fun q π hq hqB hπ ↦ ?_⟩
  have hzero : pairProductEntry L' (f ![q, π]) 0 = q := by
    have hd := hfs ![q, π] 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one h))
    have hqb := pairProductEntry_lt_of_shape hI0 hq hqB
    simpa [pairProductEntry, digit, val, Fin.snoc, hqb] using hd
  have htail : ∀ j < h,
      pairProductEntry L' (f ![q, π]) (j + 1) = pairProductEntry L π j := by
    intro j hj
    have hd := hfs ![q, π] (j + 1) (add_lt_add_left hj 1)
    have hj0 : j + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one j))
    have hp := hπ.2 j hj
    have hb : mUnpair2 (pairProductEntry L π j) < rowAt L' (j + 1) := by
      rw [hL j hj]
      exact hp.2
    have hpb := pairProductEntry_lt_of_shape hI0 hp.1 hb
    dsimp only [pairProductEntry] at hpb
    simpa [pairProductEntry, digit, val, Fin.snoc, hj0, hpb] using hd
  refine ⟨⟨hfb _, ?_⟩, hzero, htail⟩
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [hzero]
    exact ⟨hq, hqB⟩
  · have hjpos : 0 < j := lt_of_le_of_ne zero_le (Ne.symm hj0)
    have hjone : 1 ≤ j := by simpa only [zero_add] using add_one_le_iff.mpr hjpos
    have hpj : subM j 1 + 1 = j := subM_add_cancel hjone
    have hpjh : subM j 1 < h := by
      have hc : subM j 1 + 1 < h + 1 := by rw [hpj]; exact hj
      exact (add_lt_add_iff_right 1).mp hc
    rw [← hpj, htail _ hpjh, hL _ hpjh]
    exact hπ.2 _ hpjh

end Pigeonhole_Principle
