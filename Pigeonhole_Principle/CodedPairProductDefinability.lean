module

public import Pigeonhole_Principle.CodedPairProducts

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace Delta0Definable

theorem bounded_all_function {q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : Delta0Definable P) (hb : Delta0Function b) :
    Delta0Definable (fun v ↦ ∀ x < b v, P (Fin.snoc v x)) := by
  obtain ⟨B, hB, hbB⟩ := hb.2
  have hcond : Delta0Definable (fun v : Fin (q + 1) → M ↦
      v (Fin.last q) < b (v ∘ Fin.castSucc)) :=
    (Delta0Function.var (Fin.last q)).lt (hb.reindex Fin.castSucc)
  refine ((hcond.imp hP).bounded_all hB).congr fun v ↦ ?_
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by
    ext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [Fin.snoc_last, hv]
  exact ⟨fun h x hx ↦ h x (lt_trans hx (hbB v)) hx,
    fun h x _hx hxb ↦ h x hxb⟩

theorem bounded_ex_function {q : ℕ} {P : (Fin (q + 1) → M) → Prop}
    {b : (Fin q → M) → M} (hP : Delta0Definable P) (hb : Delta0Function b) :
    Delta0Definable (fun v ↦ ∃ x < b v, P (Fin.snoc v x)) :=
  (hP.not.bounded_all_function hb).not.congr (fun _ ↦ by simp)

end Delta0Definable

theorem delta0_pairProduct (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 3 → M ↦ PairProduct (v 0) (v 1) (v 2)) := by
  have he : Delta0Function (fun v : Fin 4 → M ↦ pairProductEntry (v 1) (v 2) (v 3)) :=
    .pairProductEntry hI0 (.var 1) (.var 2) (.var 3)
  have hl : Delta0Function (fun v : Fin 4 → M ↦ rowAt (v 1) (v 3)) :=
    .rowAt hI0 (.var 1) (.var 3)
  have hbody := ((Delta0Function.unpairLeft hI0 he).lt (.unpairRight hI0 he)).and
    ((Delta0Function.unpairRight hI0 he).lt hl)
  have hall := hbody.bounded_all (TermDefinable.var (0 : Fin 3))
  exact (((Delta0Function.var (2 : Fin 3)).lt
    (.pairProductBound hI0 (.var 0) (.var 1))).and hall).congr (fun _ ↦ Iff.rfl)

theorem delta0_selectedPairProduct (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 4 → M ↦
      SelectedPairProduct (v 0) (v 1) (v 2) (v 3)) := by
  have he : Delta0Function (fun v : Fin 5 → M ↦ pairProductEntry (v 1) (v 3) (v 4)) :=
    .pairProductEntry hI0 (.var 1) (.var 3) (.var 4)
  have hw : Delta0Function (fun v : Fin 5 → M ↦ rowAt (v 2) (v 4)) :=
    .rowAt hI0 (.var 2) (.var 4)
  have hleft := (Delta0Function.bit hI0 hw (.unpairLeft hI0 he)).eq (.const 1)
  have hright := (Delta0Function.bit hI0 hw (.unpairRight hI0 he)).eq (.const 1)
  have hall := (hleft.and hright).bounded_all (TermDefinable.var (0 : Fin 4))
  exact (((delta0_pairProduct hI0).reindex ![0, 1, 3]).and hall).congr
    (fun _ ↦ Iff.rfl)

theorem delta0_selection (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 4 → M ↦ Selection (v 0) (v 1) (v 2) (v 3)) := by
  have hL : Delta0Function (fun v : Fin 5 → M ↦ rowAt (v 1) (v 4)) :=
    .rowAt hI0 (.var 1) (.var 4)
  have hW : Delta0Function (fun v : Fin 5 → M ↦ rowAt (v 2) (v 4)) :=
    .rowAt hI0 (.var 2) (.var 4)
  have hl : Delta0Function (fun v : Fin 5 → M ↦ rowAt (v 3) (v 4)) :=
    .rowAt hI0 (.var 3) (.var 4)
  have hc : Delta0Function (fun v : Fin 5 → M ↦ cardMask (rowAt (v 1) (v 4))
      (rowAt (v 2) (v 4))) := by
    exact ((Delta0Function.cardMask hI0).comp ![_, _]
      (by intro i; fin_cases i <;> assumption)).congr (fun _ ↦ rfl)
  exact (((hW.lt hL.exp2).and (hc.eq hl)).bounded_all
    (TermDefinable.var (0 : Fin 4))).congr (fun _ ↦ Iff.rfl)

theorem delta0_selectionRefines (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 4 → M ↦ SelectionRefines (v 0) (v 1) (v 2) (v 3)) := by
  have hW : Delta0Function (fun v : Fin 6 → M ↦ rowAt (v 2) (v 4)) :=
    .rowAt hI0 (.var 2) (.var 4)
  have hV : Delta0Function (fun v : Fin 6 → M ↦ rowAt (v 3) (v 4)) :=
    .rowAt hI0 (.var 3) (.var 4)
  have hb := ((Delta0Function.bit hI0 hW (.var 5)).eq (.const 1)).imp
    ((Delta0Function.bit hI0 hV (.var 5)).eq (.const 1))
  have hx := hb.bounded_all_function
    (Delta0Function.rowAt hI0 (Delta0Function.var (1 : Fin 5)) (.var 4))
  exact (hx.bounded_all (TermDefinable.var (0 : Fin 4))).congr (fun _ ↦ Iff.rfl)

theorem delta0_tripleBelow (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 2 → M ↦ TripleBelow (v 0) (v 1)) := by
  have ha : Delta0Function (fun v : Fin 2 → M ↦ tripleFirst (v 1)) :=
    .unpairLeft hI0 (.var 1)
  have hb : Delta0Function (fun v : Fin 2 → M ↦ tripleSecond (v 1)) :=
    .unpairLeft hI0 (.unpairRight hI0 (.var 1))
  have hc : Delta0Function (fun v : Fin 2 → M ↦ tripleThird (v 1)) :=
    .unpairRight hI0 (.unpairRight hI0 (.var 1))
  exact (ha.lt hb).and ((hb.lt hc).and (hc.lt (.var 0)))

theorem exists_row_code (hI0 : ModelsISigma 0 M ∅)
    {f : (Fin 1 → M) → M} (hf : Delta0Function f) (h K : M)
    (hb : ∀ j < h, f ![j] < exp2 K) :
    ∃ R : M, ∀ j < h, rowAt R j = f ![j] := by
  obtain ⟨t, _, ht⟩ := hf.exists_seq_code hI0 K h hb
  exact ⟨mPair K t, fun j hj ↦ (rowAt_pair hI0 K t j).trans (ht j hj)⟩

theorem exists_row_zero (hI0 : ModelsISigma 0 M ∅) (s : M) :
    ∃ R : M, rowAt R 0 = s := by
  obtain ⟨t, _, ht⟩ := exists_tuple_code hI0 (s + 1) ![s]
    (by intro i; fin_cases i; exact ExpArith.lt_add_one s)
  refine ⟨mPair (s + 1) t, ?_⟩
  rw [rowAt_pair hI0]
  simpa only [Fin.val_zero, Nat.cast_zero, Matrix.cons_val_zero] using ht 0

end Pigeonhole_Principle
