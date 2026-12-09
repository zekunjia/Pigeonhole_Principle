module

public import Pigeonhole_Principle.GroundTripleQueries
public import Pigeonhole_Principle.UniformBoundedMasks
public import Pigeonhole_Principle.CodedSelectionShrinking

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

def ArrayTripleImage (h L W F τ : M) : Prop :=
  ∃ π < pairProductBound h L, SelectedPairProduct h L W π ∧ rowAt F π = τ

def FilteredTripleImage (h L W F E τ : M) : Prop :=
  TripleBelow E τ ∧ ArrayTripleImage h L W F τ

theorem ArrayTripleImage.mono {h L W V F τ : M} (hWV : SelectionRefines h L W V)
    (hmem : ArrayTripleImage h L W F τ) : ArrayTripleImage h L V F τ := by
  obtain ⟨π, hb, hp, he⟩ := hmem
  exact ⟨π, hb, hp.mono hWV, he⟩

theorem selectedPairProduct_of_row_eq {h L W V π : M}
    (he : ∀ j < h, rowAt W j = rowAt V j) :
    SelectedPairProduct h L W π ↔ SelectedPairProduct h L V π := by
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [he j hj]

theorem arrayTripleImage_of_row_eq {h L W V F τ : M}
    (he : ∀ j < h, rowAt W j = rowAt V j) :
    ArrayTripleImage h L W F τ ↔ ArrayTripleImage h L V F τ :=
  exists_congr fun _π ↦ and_congr_right fun _ ↦
    and_congr (selectedPairProduct_of_row_eq he) Iff.rfl

namespace Syntax

noncomputable def imageBody : UniformBoundedPredicate.{u} 7 :=
  (PairProductSyntax.selectedPairProduct.comp ![.var 0, .var 1, .var 2, .var 6]).and
    (UniformBoundedPredicate.eq (.rowAt (.var 3) (.var 6)) (.var 5))

noncomputable def filteredImage : UniformBoundedPredicate.{u} 6 :=
  (PairProductSyntax.tripleBelow.comp ![.var 4, .var 5]).and
    (imageBody.exBound (PairProductSyntax.productBound (.var 0) (.var 1)))

theorem eval_filteredImage (hI0 : ModelsISigma 0 M ∅) (v : Fin 6 → M) :
    filteredImage.{u}.eval v ↔
      FilteredTripleImage (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  have hs (π : M) : PairProductSyntax.selectedPairProduct.{u}.eval ![v 0, v 1, v 2, π] ↔
      SelectedPairProduct (v 0) (v 1) (v 2) π :=
    (PairProductSyntax.selectedPairProduct.holds_iff hI0 _).symm.trans
      (PairProductSyntax.selectedPairProduct_iff hI0 _ _ _ _)
  simp only [Matrix.cons_fin_one] at hs
  simp [filteredImage, imageBody, hs, FilteredTripleImage, ArrayTripleImage,
    PairProductSyntax.tripleBelow, TripleBelow, tripleFirst, tripleSecond, tripleThird,
    Matrix.cons_fin_one, Fin.snoc]

end Syntax

theorem exists_uniformTripleImage : ∃ R : UniformBoundedFunction.{u} 5,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (h L W F E : M),
      R.eval ![h, L, W, F, E] < exp2 (tripleIndexBound E) ∧
      ∀ τ < tripleIndexBound E, bitM (R.eval ![h, L, W, F, E]) τ = 1 ↔
        FilteredTripleImage h L W F E τ := by
  obtain ⟨R, hR⟩ := Syntax.filteredImage.exists_mask
    (UniformBoundedFunction.tripleBound (.var 4))
  refine ⟨R, fun {M} _ hI0 h L W F E ↦ ?_⟩
  obtain ⟨hb, hs⟩ := hR hI0 ![h, L, W, F, E]
  refine ⟨by simpa using hb, fun τ hτ ↦ ?_⟩
  have he := hs τ (by simpa using hτ)
  exact he.trans (by simpa using Syntax.eval_filteredImage hI0 (Fin.snoc ![h, L, W, F, E] τ))

noncomputable def imageMaskFunction : UniformBoundedFunction.{u} 5 :=
  exists_uniformTripleImage.choose

noncomputable def imageMask (h L W F E : M) : M :=
  imageMaskFunction.{u}.eval ![h, L, W, F, E]

theorem imageMask_bound (hI0 : ModelsISigma 0 M ∅) (h L W F E : M) :
    imageMask h L W F E < exp2 (tripleIndexBound E) :=
  (exists_uniformTripleImage.choose_spec hI0 h L W F E).1

theorem imageMask_bit (hI0 : ModelsISigma 0 M ∅) (h L W F E τ : M)
    (hτ : τ < tripleIndexBound E) :
    bitM (imageMask h L W F E) τ = 1 ↔ FilteredTripleImage h L W F E τ :=
  (exists_uniformTripleImage.choose_spec hI0 h L W F E).2 τ hτ

theorem imageMask_tripleSet (hI0 : ModelsISigma 0 M ∅) (h L W F E : M) :
    TripleSet E (imageMask h L W F E) :=
  ⟨imageMask_bound hI0 h L W F E,
    fun τ hτ hbit ↦ ((imageMask_bit hI0 h L W F E τ hτ).mp hbit).1⟩

end Pigeonhole_Principle.GroundTriples
