module

public import Pigeonhole_Principle.UniformBoundedPredicates

@[expose] public section

namespace Pigeonhole_Principle.PairProductSyntax

open ExpArith

universe u

noncomputable def digitWidth {r : ℕ} (L : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  let b := L.unpairLeft.exp2
  ((b.add b).mul ((b.add b).add (.const 1))).add b |>.add (.const 1)

noncomputable def productBound {r : ℕ} (h L : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  ((digitWidth L).mul h).exp2

noncomputable def entry {r : ℕ} (L π j : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  .seq (digitWidth L) π j

noncomputable def pairBody : UniformBoundedPredicate.{u} 4 :=
  let q := entry (.var 1) (.var 2) (.var 3)
  (UniformBoundedPredicate.lt q.unpairLeft q.unpairRight).and
    (UniformBoundedPredicate.lt q.unpairRight (.rowAt (.var 1) (.var 3)))

noncomputable def pairProduct : UniformBoundedPredicate.{u} 3 :=
  (UniformBoundedPredicate.lt (.var 2) (productBound (.var 0) (.var 1))).and
    (pairBody.allBound (.var 0))

noncomputable def selectedBody : UniformBoundedPredicate.{u} 5 :=
  let q := entry (.var 1) (.var 3) (.var 4)
  let w := UniformBoundedFunction.rowAt (.var 2) (.var 4)
  (UniformBoundedPredicate.eq (.bit w q.unpairLeft) (.const 1)).and
    (UniformBoundedPredicate.eq (.bit w q.unpairRight) (.const 1))

noncomputable def selectedPairProduct : UniformBoundedPredicate.{u} 4 :=
  (pairProduct.comp ![.var 0, .var 1, .var 3]).and
    (selectedBody.allBound (.var 0))

noncomputable def selectionBody : UniformBoundedPredicate.{u} 5 :=
  let L := UniformBoundedFunction.rowAt (.var 1) (.var 4)
  let W := UniformBoundedFunction.rowAt (.var 2) (.var 4)
  let l := UniformBoundedFunction.rowAt (.var 3) (.var 4)
  (UniformBoundedPredicate.lt W L.exp2).and (UniformBoundedPredicate.eq (.card L W) l)

noncomputable def selection : UniformBoundedPredicate.{u} 4 := selectionBody.allBound (.var 0)

noncomputable def refinementBody : UniformBoundedPredicate.{u} 6 :=
  (UniformBoundedPredicate.eq (.bit (.rowAt (.var 2) (.var 4)) (.var 5)) (.const 1)).imp
    (UniformBoundedPredicate.eq (.bit (.rowAt (.var 3) (.var 4)) (.var 5)) (.const 1))

noncomputable def selectionRefines : UniformBoundedPredicate.{u} 4 :=
  (refinementBody.allBound (.rowAt (.var 1) (.var 4))).allBound (.var 0)

noncomputable def tripleBelow : UniformBoundedPredicate.{u} 2 :=
  let τ := UniformBoundedFunction.var (1 : Fin 2)
  (UniformBoundedPredicate.lt τ.unpairLeft τ.unpairRight.unpairLeft).and
    ((UniformBoundedPredicate.lt τ.unpairRight.unpairLeft τ.unpairRight.unpairRight).and
      (UniformBoundedPredicate.lt τ.unpairRight.unpairRight (.var 0)))

variable {M : Type u} [ExpArith M]

@[simp] theorem eval_digitWidth {r : ℕ} (L : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (digitWidth L).eval v = pairProductDigitWidth (L.eval v) := by
  simp [digitWidth, pairProductDigitWidth, pairIndexBound]

@[simp] theorem eval_productBound {r : ℕ} (h L : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (productBound h L).eval v = pairProductBound (h.eval v) (L.eval v) := by
  simp [productBound, pairProductBound]

@[simp] theorem eval_entry {r : ℕ} (L π j : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (entry L π j).eval v = pairProductEntry (L.eval v) (π.eval v) (j.eval v) := by
  simp [entry, pairProductEntry]

theorem pairProduct_iff (hI0 : ModelsISigma 0 M ∅) (h L π : M) :
    FOHolds pairProduct.{u}.formula ![h, L, π] ↔ PairProduct h L π := by
  rw [pairProduct.{u}.holds_iff hI0]
  simp [pairProduct, pairBody, PairProduct]

theorem selectedPairProduct_iff (hI0 : ModelsISigma 0 M ∅) (h L W π : M) :
    FOHolds selectedPairProduct.{u}.formula ![h, L, W, π] ↔
      SelectedPairProduct h L W π := by
  rw [selectedPairProduct.{u}.holds_iff hI0]
  change pairProduct.eval
      (fun i ↦ (![UniformBoundedFunction.var 0, .var 1, .var 3] i).eval ![h, L, W, π]) ∧
    (selectedBody.allBound (.var 0)).eval ![h, L, W, π] ↔ _
  have hv : (fun i ↦ (![UniformBoundedFunction.var 0, .var 1, .var 3] i).eval
      ![h, L, W, π]) = ![h, L, π] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, ← pairProduct.holds_iff hI0, pairProduct_iff hI0]
  simp [selectedBody, SelectedPairProduct]

theorem selection_iff (hI0 : ModelsISigma 0 M ∅) (h L W l : M) :
    FOHolds selection.{u}.formula ![h, L, W, l] ↔ Selection h L W l := by
  rw [selection.{u}.holds_iff hI0]
  simp [selection, selectionBody, Selection]

theorem selectionRefines_iff (hI0 : ModelsISigma 0 M ∅) (h L W V : M) :
    FOHolds selectionRefines.{u}.formula ![h, L, W, V] ↔ SelectionRefines h L W V := by
  rw [selectionRefines.{u}.holds_iff hI0]
  simp [selectionRefines, refinementBody, SelectionRefines]

theorem tripleBelow_iff (hI0 : ModelsISigma 0 M ∅) (d τ : M) :
    FOHolds tripleBelow.{u}.formula ![d, τ] ↔ TripleBelow d τ := by
  rw [tripleBelow.{u}.holds_iff hI0]
  simp [tripleBelow, TripleBelow, tripleFirst, tripleSecond, tripleThird]

end Pigeonhole_Principle.PairProductSyntax
