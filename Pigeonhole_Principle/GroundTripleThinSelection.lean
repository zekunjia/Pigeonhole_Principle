module

public import Pigeonhole_Principle.GroundTripleImages

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

noncomputable def canonicalSelection (L C : M) : M := mPair (exp2 (mUnpair1 L)) C

noncomputable def canonicalSelectionBound (h L : M) : M := exp2 (exp2 (mUnpair1 L) * h)

def GoodThinSelection (h L l V F E e C : M) : Prop :=
  (Selection h L (canonicalSelection L C) l ∧
    SelectionRefines h L (canonicalSelection L C) V) ∧
  CliqueBound E (imageMask h L (canonicalSelection L C) F E) e

namespace Syntax

noncomputable def canonicalSelection {r : ℕ} (L C : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := L.unpairLeft.exp2.pair C

noncomputable def canonicalSelectionBound {r : ℕ} (H L : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := (L.unpairLeft.exp2.mul H).exp2

noncomputable def goodThin : UniformBoundedPredicate.{u} 8 :=
  let W := canonicalSelection (.var 1) (.var 7)
  let R := imageMaskFunction.comp ![.var 0, .var 1, W, .var 4, .var 5]
  ((PairProductSyntax.selection.comp ![.var 0, .var 1, W, .var 2]).and
    (PairProductSyntax.selectionRefines.comp ![.var 0, .var 1, W, .var 3])).and
      (TripleSyntax.cliqueBound.comp ![.var 5, R, .var 6])

@[simp] theorem eval_canonicalSelection {r : ℕ} (L C : UniformBoundedFunction.{u} r)
    (v : Fin r → M) :
    (canonicalSelection L C).eval v = GroundTriples.canonicalSelection (L.eval v) (C.eval v) := rfl

@[simp] theorem eval_canonicalSelectionBound {r : ℕ} (H L : UniformBoundedFunction.{u} r)
    (v : Fin r → M) :
    (canonicalSelectionBound H L).eval v =
      GroundTriples.canonicalSelectionBound (H.eval v) (L.eval v) := rfl

theorem eval_goodThin (hI0 : ModelsISigma 0 M ∅) (v : Fin 8 → M) :
    goodThin.{u}.eval v ↔
      GoodThinSelection (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  have hs (a b c d : M) : PairProductSyntax.selection.{u}.eval ![a, b, c, d] ↔
      Selection a b c d :=
    (PairProductSyntax.selection.holds_iff hI0 _).symm.trans
      (PairProductSyntax.selection_iff hI0 _ _ _ _)
  have hr (a b c d : M) : PairProductSyntax.selectionRefines.{u}.eval ![a, b, c, d] ↔
      SelectionRefines a b c d :=
    (PairProductSyntax.selectionRefines.holds_iff hI0 _).symm.trans
      (PairProductSyntax.selectionRefines_iff hI0 _ _ _ _)
  simp only [Matrix.cons_fin_one] at hs hr
  simp [goodThin, GoodThinSelection, imageMask, hs, hr, Matrix.cons_fin_one]

end Syntax

theorem exists_uniformThinChoice : ∃ C : UniformBoundedFunction.{u} 7,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (h L l V F E e : M),
      C.eval ![h, L, l, V, F, E, e] ≤ canonicalSelectionBound h L ∧
      (C.eval ![h, L, l, V, F, E, e] < canonicalSelectionBound h L →
        GoodThinSelection h L l V F E e (C.eval ![h, L, l, V, F, E, e])) ∧
      ∀ x < C.eval ![h, L, l, V, F, E, e], ¬ GoodThinSelection h L l V F E e x := by
  obtain ⟨C, hC⟩ := UniformBoundedFunction.exists_minimum Syntax.goodThin
    (Syntax.canonicalSelectionBound (.var 0) (.var 1))
  refine ⟨C, fun {M} _ hI0 h L l V F E e ↦ ?_⟩
  obtain ⟨hb, hs, hm⟩ := hC hI0 ![h, L, l, V, F, E, e]
  refine ⟨by simpa using hb, fun hx ↦ ?_, fun x hx hp ↦ ?_⟩
  · have hh := hs (by simpa using hx)
    exact (Syntax.eval_goodThin hI0 _).mp hh
  · exact hm x hx ((Syntax.eval_goodThin hI0 _).mpr hp)

noncomputable def thinChoiceFunction : UniformBoundedFunction.{u} 7 :=
  exists_uniformThinChoice.choose

noncomputable def thinChoice (h L l V F E e : M) : M :=
  thinChoiceFunction.{u}.eval ![h, L, l, V, F, E, e]

def ThinSuccess (h L l V F E e : M) : Prop :=
  thinChoice h L l V F E e < canonicalSelectionBound h L

theorem thinChoice_good (hI0 : ModelsISigma 0 M ∅) (h L l V F E e : M)
    (hs : ThinSuccess h L l V F E e) :
    GoodThinSelection h L l V F E e (thinChoice h L l V F E e) :=
  (exists_uniformThinChoice.choose_spec hI0 h L l V F E e).2.1 hs

theorem thinChoice_success_of_good (hI0 : ModelsISigma 0 M ∅) (h L l V F E e C : M)
    (hC : C < canonicalSelectionBound h L) (hgood : GoodThinSelection h L l V F E e C) :
    ThinSuccess h L l V F E e := by
  have hmin := (exists_uniformThinChoice.choose_spec hI0 h L l V F E e).2.2
  have hle : thinChoice h L l V F E e ≤ C := by
    by_contra hn
    exact hmin C (lt_of_not_ge hn) hgood
  exact hle.trans_lt hC

theorem thinChoice_success_of_selection (hI0 : ModelsISigma 0 M ∅)
    {h L l V F E e W : M} (hW : Selection h L W l) (hWV : SelectionRefines h L W V)
    (hcl : CliqueBound E (imageMask h L W F E) e) : ThinSuccess h L l V F E e := by
  obtain ⟨C, hC, he, hc⟩ := hW.exists_canonical_code hI0
  refine thinChoice_success_of_good hI0 h L l V F E e C hC ⟨⟨hc, ?_⟩, ?_⟩
  · intro j hj x hx hbit
    change bitM (rowAt (mPair (exp2 (mUnpair1 L)) C) j) x = 1 at hbit
    rw [he j hj] at hbit
    exact hWV j hj x hx hbit
  · apply hcl.mono_graph
    intro x hx y hy z hz hxy hyz hbit
    have ht : tripleCode x y z < tripleIndexBound E :=
      tripleCode_lt_bound hI0 hx.le hy.le hz.le
    rw [imageMask_bit hI0 _ _ _ _ _ _ ht] at hbit ⊢
    exact ⟨hbit.1, (arrayTripleImage_of_row_eq he).mp hbit.2⟩

end Pigeonhole_Principle.GroundTriples
