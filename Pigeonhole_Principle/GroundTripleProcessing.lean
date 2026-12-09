module

public import Pigeonhole_Principle.GroundTriplePhase

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

structure ProcessingResult (M : Type u) where
  array1 : M
  array2 : M
  array3 : M
  selection1 : M
  selection2 : M
  selection3 : M
  image1 : M
  image2 : M
  image3 : M
  color1 : M
  color2 : M
  color3 : M

variable {M : Type u} [ExpArith M]

noncomputable def processRequest (p h L A d₁ d₂ d₃ χ : M) : ProcessingResult M :=
  let E := parameterE p
  let e := parameterE0 p
  let V := fullSelection h L
  let F₁ := tripleTargetArray p h L A
  let W₁ := phaseSelection h L d₁ V F₁ E e
  let R₁ := phaseImage h L d₁ V F₁ E e
  let χ₁ := phaseColor h L d₁ V F₁ E e χ 0
  let F₂ := sequenceTargetArray p h L A χ₁ 0
  let W₂ := phaseSelection h L d₂ W₁ F₂ E e
  let R₂ := phaseImage h L d₂ W₁ F₂ E e
  let χ₂ := phaseColor h L d₂ W₁ F₂ E e χ₁ 0
  let F₃ := sequenceTargetArray p h L A χ₂ 1
  let W₃ := phaseSelection h L d₃ W₂ F₃ E e
  let R₃ := phaseImage h L d₃ W₂ F₃ E e
  let χ₃ := phaseColor h L d₃ W₂ F₃ E e χ₂ 1
  ⟨F₁, F₂, F₃, W₁, W₂, W₃, R₁, R₂, R₃, χ₁, χ₂, χ₃⟩

noncomputable def processRequestCode (p h L A d₁ d₂ d₃ χ : M) : M :=
  let R := processRequest p h L A d₁ d₂ d₃ χ
  mPair R.color3 (mPair R.image1 (mPair R.image2 R.image3))

namespace Syntax

@[simp] theorem eval_fullSelectionFunction (v : Fin 2 → M) :
    fullSelectionFunction.{u}.eval v = fullSelection (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rfl

@[simp] theorem eval_tripleTargetArrayFunction (v : Fin 4 → M) :
    tripleTargetArrayFunction.{u}.eval v = tripleTargetArray (v 0) (v 1) (v 2) (v 3) := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rfl

@[simp] theorem eval_sequenceTargetArrayFunction (v : Fin 6 → M) :
    sequenceTargetArrayFunction.{u}.eval v =
      sequenceTargetArray (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rfl

noncomputable def processRequest : UniformBoundedFunction.{u} 8 :=
  let P : UniformBoundedFunction.{u} 8 := .var 0
  let H : UniformBoundedFunction.{u} 8 := .var 1
  let L : UniformBoundedFunction.{u} 8 := .var 2
  let A : UniformBoundedFunction.{u} 8 := .var 3
  let E := P.unpairRight
  let e := P.unpairLeft.unpairRight
  let V := fullSelectionFunction.comp ![H, L]
  let F₁ := tripleTargetArrayFunction.comp ![P, H, L, A]
  let W₁ := phaseSelection.comp ![H, L, .var 4, V, F₁, E, e]
  let R₁ := phaseImage.comp ![H, L, .var 4, V, F₁, E, e]
  let χ₁ := phaseColor.comp ![H, L, .var 4, V, F₁, E, e, .var 7, .const 0]
  let F₂ := sequenceTargetArrayFunction.comp ![P, H, L, A, χ₁, .const 0]
  let W₂ := phaseSelection.comp ![H, L, .var 5, W₁, F₂, E, e]
  let R₂ := phaseImage.comp ![H, L, .var 5, W₁, F₂, E, e]
  let χ₂ := phaseColor.comp ![H, L, .var 5, W₁, F₂, E, e, χ₁, .const 0]
  let F₃ := sequenceTargetArrayFunction.comp ![P, H, L, A, χ₂, .const 1]
  let R₃ := phaseImage.comp ![H, L, .var 6, W₂, F₃, E, e]
  let χ₃ := phaseColor.comp ![H, L, .var 6, W₂, F₃, E, e, χ₂, .const 1]
  χ₃.pair (R₁.pair (R₂.pair R₃))

@[simp] theorem eval_processRequest (v : Fin 8 → M) :
    processRequest.{u}.eval v =
      processRequestCode (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  simp [processRequest, processRequestCode, GroundTriples.processRequest,
    parameterE, parameterE0, parameterA]

end Syntax

theorem processRequest_extends (hI0 : ModelsISigma 0 M ∅) (p h L A d₁ d₂ d₃ χ : M) :
    Extends (parameterE p) χ (processRequest p h L A d₁ d₂ d₃ χ).color3 := by
  let R := processRequest p h L A d₁ d₂ d₃ χ
  have h1 : Extends (parameterE p) χ R.color1 := phaseColor_extends hI0 _ _ _ _ _ _ _ _ _
  have h2 : Extends (parameterE p) R.color1 R.color2 := phaseColor_extends hI0 _ _ _ _ _ _ _ _ _
  have h3 : Extends (parameterE p) R.color2 R.color3 := phaseColor_extends hI0 _ _ _ _ _ _ _ _ _
  exact h1.trans (h2.trans h3)

theorem processRequest_isColoring (hI0 : ModelsISigma 0 M ∅)
    {p h L A d₁ d₂ d₃ χ : M} (hχ : IsColoring (parameterE p) χ) :
    IsColoring (parameterE p) (processRequest p h L A d₁ d₂ d₃ χ).color1 ∧
    IsColoring (parameterE p) (processRequest p h L A d₁ d₂ d₃ χ).color2 ∧
    IsColoring (parameterE p) (processRequest p h L A d₁ d₂ d₃ χ).color3 := by
  let R := processRequest p h L A d₁ d₂ d₃ χ
  have h1 : IsColoring (parameterE p) R.color1 := phaseColor_isColoring hI0 hχ
  have h2 : IsColoring (parameterE p) R.color2 := phaseColor_isColoring hI0 h1
  exact ⟨h1, h2, phaseColor_isColoring hI0 h2⟩

theorem processRequest_cliqueBounds (hI0 : ModelsISigma 0 M ∅)
    (p h L A d₁ d₂ d₃ χ : M) (he : 2 ≤ parameterE0 p) :
    CliqueBound (parameterE p) (processRequest p h L A d₁ d₂ d₃ χ).image1 (parameterE0 p) ∧
    CliqueBound (parameterE p) (processRequest p h L A d₁ d₂ d₃ χ).image2 (parameterE0 p) ∧
    CliqueBound (parameterE p) (processRequest p h L A d₁ d₂ d₃ χ).image3 (parameterE0 p) :=
  ⟨phaseImage_cliqueBound hI0 _ _ _ _ _ _ _ he,
    phaseImage_cliqueBound hI0 _ _ _ _ _ _ _ he,
    phaseImage_cliqueBound hI0 _ _ _ _ _ _ _ he⟩

theorem processRequest_domain (hI0 : ModelsISigma 0 M ∅)
    (p h L A d₁ d₂ d₃ χ τ : M) (hτ : τ < tripleIndexBound (parameterE p))
    (hn : colorValue (processRequest p h L A d₁ d₂ d₃ χ).color3 τ ≠ 0) :
    colorValue χ τ ≠ 0 ∨ bitM (processRequest p h L A d₁ d₂ d₃ χ).image1 τ = 1 ∨
      bitM (processRequest p h L A d₁ d₂ d₃ χ).image2 τ = 1 ∨
      bitM (processRequest p h L A d₁ d₂ d₃ χ).image3 τ = 1 := by
  let R := processRequest p h L A d₁ d₂ d₃ χ
  have h3 : colorValue R.color2 τ ≠ 0 ∨ bitM R.image3 τ = 1 :=
    phaseColor_domain hI0 _ _ _ _ _ _ _ _ _ τ hτ hn
  rcases h3 with h3 | h3
  · have h2 : colorValue R.color1 τ ≠ 0 ∨ bitM R.image2 τ = 1 :=
      phaseColor_domain hI0 _ _ _ _ _ _ _ _ _ τ hτ h3
    rcases h2 with h2 | h2
    · have h1 : colorValue χ τ ≠ 0 ∨ bitM R.image1 τ = 1 :=
        phaseColor_domain hI0 _ _ _ _ _ _ _ _ _ τ hτ h2
      exact h1.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h3))

end Pigeonhole_Principle.GroundTriples
