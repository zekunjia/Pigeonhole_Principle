module

public import Pigeonhole_Principle.GroundStandardSound
public import Pigeonhole_Principle.GroundCompleteness
public import Pigeonhole_Principle.SeparatorCountermodelReduction

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch

universe u

theorem universal_sequence :
    ∃ occ : FOFormula 1, occ.IsSigma 2 ∧ SeparatorDiagonal.UniversalSequenceProperty.{u} occ := by
  obtain ⟨δ,hδ⟩ := exists_prescription.{u}
  exact universal_sequence_of_ground (constraint δ) signedJumpMatrix (standardSound δ hδ) (endComplete δ hδ)

end Pigeonhole_Principle.UniversalSequence.GroundSearch

namespace Pigeonhole_Principle.SeparatorDiagonal

open Randomness

theorem exists_fixed_diagonal_countermodel :
    ∃ φ : FOFormula 4, φ.IsSigma 2 ∧
      ∃ (M : Type) (arith : ExpArith M), let _ := arith
        Countable M ∧ ModelsFirstOrderISigma 1 M ∧ ModelsGPHP 2 M ∧ ¬ Sep φ M := by
  obtain ⟨occ,hocc,extensions⟩ := UniversalSequence.GroundSearch.universal_sequence.{0}
  exact ⟨formula.{0} occ hocc,formula_sigma ..,countermodel_of_universal_sequence occ hocc extensions⟩

/-- A countable model of IΣ₁ with generalized pigeonhole for Σ₂ formulas has a fixed
Σ₂-definable family of partial injections [0, 2^(2j+1)) → [0, 2^j) that are total for
cofinally many j. -/
theorem exists_generalizedPigeonhole_model_without_universal_separator :
    ∃ (M : Type) (arith : ExpArith M), let _ := arith
      Countable M ∧ ModelsFirstOrderISigma 1 M ∧ ModelsGPHP 2 M ∧ ¬ Sep universalSeparatorFormula.{0} M := by
  obtain ⟨φ,hφ,M,arith,h⟩ := exists_fixed_diagonal_countermodel
  let _ : ExpArith M := arith
  obtain ⟨ct,hi,hg,hsep⟩ := h
  exact ⟨M,arith,ct,hi,hg,fun h ↦ hsep (universalSeparator_implies_separator hi φ hφ h)⟩

end Pigeonhole_Principle.SeparatorDiagonal
