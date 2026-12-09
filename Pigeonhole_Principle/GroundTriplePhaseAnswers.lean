module

public import Pigeonhole_Principle.GroundTripleRunAvoidance
public import Pigeonhole_Principle.GroundTripleProcessingSuccess
public import Pigeonhole_Principle.GroundTripleWitnessFormula

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def AvoidsCompleteSequences (p χ : M) : Prop :=
  ∀ σ, IncreasingRow (parameterC p) (parameterE p) σ →
    ∃ j, TripleBelow (parameterC p) j ∧ colorValue χ (rowTriple σ j) = 0

theorem runColor_avoidsCompleteSequences (hI0 : ModelsISigma 0 M ∅)
    (p T Q : M) (he : 2 ≤ parameterE0 p)
    (hRamsey : ramseyBound 3 (parameterE0 p + 1) (3 * parameterE0 p) ≤ parameterC p) :
    AvoidsCompleteSequences p (runColor p T Q) := by
  intro σ hσ
  obtain ⟨j, _, hj, hz⟩ := runColor_has_uncolored_triple hI0 p T Q σ he hσ hRamsey
  exact ⟨j, hj, hz⟩

theorem AvoidsCompleteSequences.of_extends (hI0 : ModelsISigma 0 M ∅)
    {p χ χ' : M} (h : AvoidsCompleteSequences p χ') (hext : Extends (parameterE p) χ χ') :
    AvoidsCompleteSequences p χ := by
  intro σ hσ
  obtain ⟨j, hj, hz⟩ := h σ hσ
  refine ⟨j, hj, ?_⟩
  by_contra hn
  have hh := hext (rowTriple σ j) ((hσ.rowTriple_below hI0 hj).lt_bound hI0) hn
  exact hn (hh.symm.trans hz)

theorem IsColoring.exists_color {E χ τ : M} (hχ : IsColoring E χ)
    (hτ : τ < tripleIndexBound E) (hn : colorValue χ τ ≠ 0) :
    ∃ i < 2, HasColor χ τ i := by
  have h3 := (hχ.2 τ hτ hn).2
  have h2 : colorValue χ τ ≤ 2 := lt_add_one_iff.mp
    (by simpa only [show (2 : M) + 1 = 3 from by norm_num] using h3)
  rcases lt_trichotomy (colorValue χ τ) 1 with h1 | h1 | h1
  · have hz : colorValue χ τ = 0 := le_antisymm
      (lt_add_one_iff.mp (by simpa only [zero_add] using h1)) zero_le
    exact (hn hz).elim
  · refine ⟨0, ExpArith.two_pos, ?_, ExpArith.two_pos⟩
    simpa only [zero_add] using h1
  · have h2' : 2 ≤ colorValue χ τ := by
      simpa only [one_add_one_eq_two] using add_one_le_iff.mpr h1
    refine ⟨1, one_lt_two, ?_, one_lt_two⟩
    simpa only [one_add_one_eq_two] using le_antisymm h2 h2'

theorem phaseColor_answers_triple (hI0 : ModelsISigma 0 M ∅)
    {p h L l V A χ π : M}
    (hs : ThinSuccess h L l V (tripleTargetArray p h L A) (parameterE p) (parameterE0 p))
    (hχ : IsColoring (parameterE p) χ)
    (hπ : SelectedPairProduct h L
      (phaseSelection h L l V (tripleTargetArray p h L A) (parameterE p) (parameterE0 p)) π)
    (hq : TripleQuery p (rowAt A π)) :
    ∃ i < 2, HasColor
      (phaseColor h L l V (tripleTargetArray p h L A) (parameterE p) (parameterE0 p) χ 0)
      (mUnpair2 (rowAt A π)) i := by
  by_cases hz : colorValue χ (mUnpair2 (rowAt A π)) = 0
  · refine ⟨0, ExpArith.two_pos, phaseColor_colors_image hI0 hs ExpArith.two_pos ?_ hz⟩
    refine ⟨hq.2, π, hπ.1.1, hπ, ?_⟩
    rw [tripleTargetArray_value hI0 _ _ _ _ _ hπ.1.1, tripleTarget_of_query hq]
  · obtain ⟨i, hi, hc⟩ := hχ.exists_color (hq.2.lt_bound hI0) hz
    exact ⟨i, hi, (phaseColor_extends hI0 _ _ _ _ _ _ _ _ _).hasColor (hq.2.lt_bound hI0) hc⟩

theorem phaseColor_answers_sequence (hI0 : ModelsISigma 0 M ∅)
    {p h L l V A χ i π : M} (hi : i < 2)
    (hs : ThinSuccess h L l V (sequenceTargetArray p h L A χ i) (parameterE p) (parameterE0 p))
    (havoid : AvoidsCompleteSequences p χ)
    (hπ : SelectedPairProduct h L
      (phaseSelection h L l V (sequenceTargetArray p h L A χ i) (parameterE p) (parameterE0 p)) π)
    (hq : SequenceQuery p (rowAt A π)) :
    ∃ j, TripleBelow (parameterC p) j ∧ HasColor
      (phaseColor h L l V (sequenceTargetArray p h L A χ i) (parameterE p) (parameterE0 p) χ i)
      (rowTriple (mUnpair2 (rowAt A π)) j) i := by
  classical
  by_cases hex : ∃ j, TripleBelow (parameterC p) j ∧
      HasColor χ (rowTriple (mUnpair2 (rowAt A π)) j) i
  · obtain ⟨j, hj, hc⟩ := hex
    exact ⟨j, hj, (phaseColor_extends hI0 _ _ _ _ _ _ _ _ _).hasColor
      ((hq.2.rowTriple_below hI0 hj).lt_bound hI0) hc⟩
  · have hn : NoSequenceColor p (rowAt A π) χ i := by
      intro j _hj htri hc
      exact hex ⟨j, htri, hc, hi⟩
    obtain ⟨j, hj, hz⟩ := havoid (mUnpair2 (rowAt A π)) hq.2
    have hu : UncoloredSequenceTriple p (rowAt A π) χ
        (rowTriple (mUnpair2 (rowAt A π)) j) :=
      ⟨hq.2.rowTriple_below hI0 hj, ⟨j, hj.lt_bound hI0, hj, rfl⟩, hz⟩
    have htarget := sequenceTarget_uncolored hI0 hq hn ⟨_, hu⟩
    obtain ⟨k, _hk, hktri, hkEq⟩ := htarget.2.1
    refine ⟨k, hktri, ?_⟩
    rw [hkEq]
    apply phaseColor_colors_image hI0 hs hi _ htarget.2.2
    refine ⟨htarget.1, π, hπ.1.1, hπ, ?_⟩
    exact sequenceTargetArray_value hI0 _ _ _ _ _ _ _ hπ.1.1

end Pigeonhole_Principle.GroundTriples
