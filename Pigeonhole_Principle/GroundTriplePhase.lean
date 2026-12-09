module

public import Pigeonhole_Principle.GroundTripleArrays
public import Pigeonhole_Principle.GroundTripleThinSelection

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

noncomputable def phaseSelection (h L l V F E e : M) : M :=
  canonicalSelection L (thinChoice h L l V F E e)

noncomputable def phaseImage (h L l V F E e : M) : M := by
  classical
  exact if ThinSuccess h L l V F E e then imageMask h L (phaseSelection h L l V F E e) F E else 0

noncomputable def phaseColor (h L l V F E e χ i : M) : M :=
  updateColor E χ (phaseImage h L l V F E e) i

namespace Syntax

noncomputable def thinSuccess : UniformBoundedPredicate.{u} 7 :=
  .lt thinChoiceFunction (canonicalSelectionBound (.var 0) (.var 1))

noncomputable def phaseSelection : UniformBoundedFunction.{u} 7 :=
  canonicalSelection (.var 1) thinChoiceFunction

noncomputable def phaseImage : UniformBoundedFunction.{u} 7 :=
  .ite thinSuccess (imageMaskFunction.comp ![.var 0, .var 1, phaseSelection, .var 4, .var 5]) (.const 0)

noncomputable def phaseColor : UniformBoundedFunction.{u} 9 :=
  colorUpdateFunction.comp ![.var 5, .var 7,
    phaseImage.comp ![.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6], .var 8]

theorem eval_thinSuccess (v : Fin 7 → M) :
    thinSuccess.{u}.eval v ↔ ThinSuccess (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [thinSuccess, ThinSuccess, thinChoice]

@[simp] theorem eval_phaseSelection (v : Fin 7 → M) :
    phaseSelection.{u}.eval v =
      GroundTriples.phaseSelection (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [phaseSelection, GroundTriples.phaseSelection, thinChoice]

@[simp] theorem eval_phaseImage (v : Fin 7 → M) :
    phaseImage.{u}.eval v =
      GroundTriples.phaseImage (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  classical
  simp [phaseImage, GroundTriples.phaseImage, eval_thinSuccess, imageMask, Matrix.cons_fin_one]

@[simp] theorem eval_phaseColor (v : Fin 9 → M) :
    phaseColor.{u}.eval v =
      GroundTriples.phaseColor (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  simp [phaseColor, GroundTriples.phaseColor, updateColor, Matrix.cons_fin_one]

end Syntax

theorem cliqueBound_zero (hI0 : ModelsISigma 0 M ∅) (E e : M) (he : 2 ≤ e) :
    CliqueBound E 0 e := by
  intro H _hH hcl
  by_contra hn
  have hcard : 3 ≤ cardMask E H := by
    have hh : 2 < cardMask E H := he.trans_lt (lt_of_not_ge hn)
    simpa only [show (2 : M) + 1 = 3 from by norm_num] using add_one_le_iff.mpr hh
  obtain ⟨c, _hc, hs, hi⟩ := exists_coded_enumeration hI0 E H 3 hcard
  have h0 : (0 : M) < 3 := by norm_num
  have h1 : (1 : M) < 3 := by norm_num
  have h2 : (2 : M) < 3 := by norm_num
  have hh := hcl (seqAt E c 0) (hs 0 h0).1 (seqAt E c 1) (hs 1 h1).1
    (seqAt E c 2) (hs 2 h2).1 (hi 0 1 zero_lt_one h1) (hi 1 2 one_lt_two h2)
    (hs 0 h0).2.1 (hs 1 h1).2.1 (hs 2 h2).2.1
  rw [bitM_zero] at hh
  exact zero_ne_one hh

theorem phaseImage_bound (hI0 : ModelsISigma 0 M ∅) (h L l V F E e : M) :
    phaseImage h L l V F E e < exp2 (tripleIndexBound E) := by
  classical
  by_cases hs : ThinSuccess h L l V F E e
  · simpa [phaseImage, hs] using imageMask_bound hI0 h L (phaseSelection h L l V F E e) F E
  · simp [phaseImage, hs, exp2_pos]

theorem phaseImage_cliqueBound (hI0 : ModelsISigma 0 M ∅) (h L l V F E e : M)
    (he : 2 ≤ e) : CliqueBound E (phaseImage h L l V F E e) e := by
  classical
  by_cases hs : ThinSuccess h L l V F E e
  · simpa only [phaseImage, ite_eq_left hs, phaseSelection]
      using (thinChoice_good hI0 h L l V F E e hs).2
  · simpa [phaseImage, hs] using cliqueBound_zero hI0 E e he

theorem phaseColor_bound (hI0 : ModelsISigma 0 M ∅) (h L l V F E e χ i : M) :
    phaseColor h L l V F E e χ i < exp2 (2 * tripleIndexBound E) :=
  updateColor_bound hI0 E χ _ i

theorem phaseColor_extends (hI0 : ModelsISigma 0 M ∅) (h L l V F E e χ i : M) :
    Extends E χ (phaseColor h L l V F E e χ i) :=
  updateColor_extends hI0 E χ _ i

theorem phaseColor_isColoring (hI0 : ModelsISigma 0 M ∅) {h L l V F E e χ i : M}
    (hχ : IsColoring E χ) : IsColoring E (phaseColor h L l V F E e χ i) :=
  updateColor_isColoring hI0 hχ

theorem phaseColor_domain (hI0 : ModelsISigma 0 M ∅) (h L l V F E e χ i τ : M)
    (hτ : τ < tripleIndexBound E) (hn : colorValue (phaseColor h L l V F E e χ i) τ ≠ 0) :
    colorValue χ τ ≠ 0 ∨ bitM (phaseImage h L l V F E e) τ = 1 := by
  classical
  by_cases hz : colorValue χ τ = 0
  · right
    rw [phaseColor, updateColor_value hI0 _ _ _ _ _ hτ] at hn
    by_contra hbit
    simp [updateColorDigit, hbit, hz] at hn
  · exact Or.inl hz

theorem phaseColor_colors_image (hI0 : ModelsISigma 0 M ∅)
    {h L l V F E e χ i τ : M} (hs : ThinSuccess h L l V F E e)
    (hi : i < 2) (hτ : FilteredTripleImage h L (phaseSelection h L l V F E e) F E τ)
    (hz : colorValue χ τ = 0) : HasColor (phaseColor h L l V F E e χ i) τ i := by
  classical
  have hb := hτ.1.lt_bound hI0
  have hbit : bitM (phaseImage h L l V F E e) τ = 1 := by
    simpa only [phaseImage, ite_eq_left hs] using (imageMask_bit hI0 _ _ _ _ _ _ hb).mpr hτ
  refine ⟨?_, hi⟩
  rw [phaseColor, updateColor_value hI0 _ _ _ _ _ hb]
  simp [updateColorDigit, hz, hbit, hi, hτ.1]

end Pigeonhole_Principle.GroundTriples
