module

public import Pigeonhole_Principle.GroundTriplePhaseAnswers
public import Pigeonhole_Principle.GroundTripleRunFormula

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def AnswersQuery (p χ s : M) : Prop :=
  (TripleQuery p s → ∃ i < 2, HasColor χ (mUnpair2 s) i) ∧
    (SequenceQuery p s → ∃ j₀ j₁,
      TripleBelow (parameterC p) j₀ ∧ TripleBelow (parameterC p) j₁ ∧
        HasColor χ (rowTriple (mUnpair2 s) j₀) 0 ∧
          HasColor χ (rowTriple (mUnpair2 s) j₁) 1)

theorem AnswersQuery.of_extends (hI0 : ModelsISigma 0 M ∅) {p χ χ' s : M}
    (h : AnswersQuery p χ s) (hext : Extends (parameterE p) χ χ') : AnswersQuery p χ' s := by
  constructor
  · intro ht
    obtain ⟨i, hi, hc⟩ := h.1 ht
    exact ⟨i, hi, hext.hasColor (ht.2.lt_bound hI0) hc⟩
  · intro hs
    obtain ⟨j₀, j₁, hj₀, hj₁, hc₀, hc₁⟩ := h.2 hs
    exact ⟨j₀, j₁, hj₀, hj₁,
      hext.hasColor ((hs.2.rowTriple_below hI0 hj₀).lt_bound hI0) hc₀,
      hext.hasColor ((hs.2.rowTriple_below hI0 hj₁).lt_bound hI0) hc₁⟩

theorem processRequest_extends_intermediate (hI0 : ModelsISigma 0 M ∅)
    (p h L A d₁ d₂ d₃ χ : M) :
    let R := processRequest p h L A d₁ d₂ d₃ χ
    Extends (parameterE p) R.color1 R.color3 ∧ Extends (parameterE p) R.color2 R.color3 := by
  let R := processRequest p h L A d₁ d₂ d₃ χ
  have h12 : Extends (parameterE p) R.color1 R.color2 :=
    phaseColor_extends hI0 _ _ _ _ _ _ _ _ _
  have h23 : Extends (parameterE p) R.color2 R.color3 :=
    phaseColor_extends hI0 _ _ _ _ _ _ _ _ _
  exact ⟨h12.trans h23, h23⟩

theorem processRequest_answers (hI0 : ModelsISigma 0 M ∅)
    (p h L A d₁ d₂ d₃ χ : M)
    (hχ : IsColoring (parameterE p) χ)
    (hs₁ : ThinSuccess h L d₁ (fullSelection h L)
      (processRequest p h L A d₁ d₂ d₃ χ).array1 (parameterE p) (parameterE0 p))
    (hs₂ : ThinSuccess h L d₂ (processRequest p h L A d₁ d₂ d₃ χ).selection1
      (processRequest p h L A d₁ d₂ d₃ χ).array2 (parameterE p) (parameterE0 p))
    (hs₃ : ThinSuccess h L d₃ (processRequest p h L A d₁ d₂ d₃ χ).selection2
      (processRequest p h L A d₁ d₂ d₃ χ).array3 (parameterE p) (parameterE0 p))
    (ha₁ : AvoidsCompleteSequences p (processRequest p h L A d₁ d₂ d₃ χ).color1)
    (ha₂ : AvoidsCompleteSequences p (processRequest p h L A d₁ d₂ d₃ χ).color2) :
    ∀ π, SelectedPairProduct h L (processRequest p h L A d₁ d₂ d₃ χ).selection3 π →
      AnswersQuery p (processRequest p h L A d₁ d₂ d₃ χ).color3 (rowAt A π) := by
  let R := processRequest p h L A d₁ d₂ d₃ χ
  have h21 : SelectionRefines h L R.selection2 R.selection1 :=
    (thinChoice_good hI0 _ _ _ _ _ _ _ hs₂).1.2
  have h32 : SelectionRefines h L R.selection3 R.selection2 :=
    (thinChoice_good hI0 _ _ _ _ _ _ _ hs₃).1.2
  have h13 := (processRequest_extends_intermediate hI0 p h L A d₁ d₂ d₃ χ).1
  have h23 := (processRequest_extends_intermediate hI0 p h L A d₁ d₂ d₃ χ).2
  intro π hπ
  have hπ₂ := SelectedPairProduct.mono h32 hπ
  have hπ₁ := SelectedPairProduct.mono h21 hπ₂
  constructor
  · intro ht
    obtain ⟨i, hi, hc⟩ := phaseColor_answers_triple hI0 hs₁ hχ hπ₁ ht
    exact ⟨i, hi, h13.hasColor (ht.2.lt_bound hI0) hc⟩
  · intro hs
    obtain ⟨j₀, hj₀, hc₀⟩ := phaseColor_answers_sequence hI0 ExpArith.two_pos hs₂ ha₁ hπ₂ hs
    obtain ⟨j₁, hj₁, hc₁⟩ := phaseColor_answers_sequence hI0 one_lt_two hs₃ ha₂ hπ hs
    exact ⟨j₀, j₁, hj₀, hj₁,
      h23.hasColor ((hs.2.rowTriple_below hI0 hj₀).lt_bound hI0) hc₀, hc₁⟩

theorem exists_queryWitness_of_run_answer (hI0 : ModelsISigma 0 M ∅)
    {C : FOFormula 3} (κ : FOFormula 4)
    (hintro : ∀ p T Q τ i : M,
      RequestTable C (parameterA p) (parameterE0 p) T Q → TripleBelow (parameterE p) τ →
        HasColor (runColor p T Q) τ i → ∃ z, FOHolds κ ![z, τ, i, p])
    {p T Q s : M} (hQ : RequestTable C (parameterA p) (parameterE0 p) T Q)
    (hans : AnswersQuery p (runColor p T Q) s) : ∃ w, QueryWitness κ w s p := by
  apply exists_queryWitness hI0 κ s p
  · intro ht
    obtain ⟨i, hi, hc⟩ := hans.1 ht
    exact ⟨i, hi, hintro p T Q _ i hQ ht.2 hc⟩
  · intro hs
    obtain ⟨j₀, j₁, hj₀, hj₁, hc₀, hc₁⟩ := hans.2 hs
    obtain ⟨z₀, hz₀⟩ := hintro p T Q _ 0 hQ (hs.2.rowTriple_below hI0 hj₀) hc₀
    obtain ⟨z₁, hz₁⟩ := hintro p T Q _ 1 hQ (hs.2.rowTriple_below hI0 hj₁) hc₁
    exact ⟨j₀, j₁, hj₀, hj₁, z₀, z₁, hz₀, hz₁⟩

end Pigeonhole_Principle.GroundTriples
