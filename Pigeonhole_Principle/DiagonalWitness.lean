module

public import Pigeonhole_Principle.Incomparability
public import Pigeonhole_Principle.OrderedProgram

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open Randomness

open UniversalSequence.GroundSearch.Ordered

noncomputable def diagonalOrderedGraph : FOFormula 1 := exists_ordered_sequence.{0}.choose

theorem diagonalOrderedGraph_sigma : diagonalOrderedGraph.IsSigma 2 := exists_ordered_sequence.{0}.choose_spec.1

theorem diagonalOrderedGraph_extension : OrderedSequenceProperty.{0} diagonalOrderedGraph :=
  exists_ordered_sequence.{0}.choose_spec.2

noncomputable def diagonalOccurrence : FOFormula 1 :=
  (exists_occurrence_of_ordered diagonalOrderedGraph diagonalOrderedGraph_sigma diagonalOrderedGraph_extension).choose

theorem diagonalOccurrence_sigma : diagonalOccurrence.IsSigma 2 :=
  (exists_occurrence_of_ordered diagonalOrderedGraph diagonalOrderedGraph_sigma diagonalOrderedGraph_extension).choose_spec.1

theorem diagonalOccurrence_extension : UniversalSequenceProperty.{0} diagonalOccurrence :=
  (exists_occurrence_of_ordered diagonalOrderedGraph diagonalOrderedGraph_sigma diagonalOrderedGraph_extension).choose_spec.2.1

theorem diagonalOccurrence_iff {M : Type} [ExpArith M] (hi : ModelsFirstOrderISigma 1 M) (x : M) :
    FOHolds diagonalOccurrence ![x] ↔ ∃ i, FOHolds diagonalOrderedGraph ![ExpArith.mPair i x] :=
  (exists_occurrence_of_ordered diagonalOrderedGraph diagonalOrderedGraph_sigma diagonalOrderedGraph_extension).choose_spec.2.2 hi x

theorem diagonalOccurrence_program :
    ∃ r e : ℕ, UniversalSequence.OrderedMachine.SequenceProperty.{0} r e diagonalOccurrence ∧
      FoundationBridge.CalculusProvable paTheory
        (finiteSequenceSentence.{0}
          (UniversalSequence.OrderedMachine.computesFormula.{0} r e)) :=
  UniversalSequence.OrderedMachine.machine_for_graph_with_proof diagonalOrderedGraph diagonalOccurrence
    diagonalOrderedGraph_sigma diagonalOrderedGraph_extension diagonalOccurrence_iff

noncomputable def diagonalFormula : FOFormula 4 := formula.{0} diagonalOccurrence diagonalOccurrence_sigma

theorem diagonalFormula_sigma : diagonalFormula.IsSigma 2 := formula_sigma ..

/-- A countable model of IΣ₁ with generalized pigeonhole for Σ₂ formulas has a fixed
Σ₂-definable family of partial injections [0, 2^(2j+1)) → [0, 2^j) that are total for
cofinally many j. -/
theorem exists_generalizedPigeonhole_model_without_diagonal_separator :
    ∃ (M : Type) (arith : ExpArith M), let _ := arith
      Countable M ∧ ModelsFirstOrderISigma 1 M ∧ ModelsGPHP 2 M ∧ ¬ Sep diagonalFormula M :=
  countermodel_of_universal_sequence diagonalOccurrence diagonalOccurrence_sigma
    diagonalOccurrence_extension

end Pigeonhole_Principle.SeparatorDiagonal

namespace Pigeonhole_Principle.FirstOrderComparison

open Randomness SeparatorDiagonal

theorem source_gamma_mem_difference : OracleMultitape.gammaSentence.{0} ∈ G \ H := by
  refine ⟨?_,?_⟩
  · apply FoundationBridge.calculusProvable_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
    intro M _ hm
    obtain ⟨hi,hg⟩ := FirstOrderProof.modelsGPHPBaseTheory_iff.mp hm
    exact (OracleMultitape.gammaSentence_iff_gphp hi).mpr hg
  · obtain ⟨K,ar,h⟩ := exists_randomness_model_without_generalizedPigeonhole
    let _ : ExpArith K := ar
    obtain ⟨_,hi,_,S,_,rca,ran,_,_,_,hg⟩ := h
    apply HenkinBridge.not_calculusProvable_of_countermodel ((SecondOrderProof.modelsRCA0RANTheory_iff S).mpr ⟨rca,ran⟩)
    exact fun h ↦ hg ((OracleMultitape.gammaSentence_iff_gphp hi).mp h)

/-- IΣ₁ with generalized pigeonhole for Σ₂ formulas and the first-order consequences of RCA₀
with relative 2-randomness are incomparable. Each theory proves an arithmetic sentence
that the other fails to prove. -/
theorem generalizedPigeonhole_randomness_incomparable_diagonal : OracleMultitape.gammaSentence.{0} ∈ G \ H ∧
    SeparatorSyntax.sentence diagonalFormula ∈ H \ G ∧ (¬ G ⊆ H) ∧ (¬ H ⊆ G) := by
  obtain ⟨M,ar,h⟩ := exists_generalizedPigeonhole_model_without_diagonal_separator
  let _ : ExpArith M := ar
  obtain ⟨_,hi,hg,fail⟩ := h
  exact ⟨source_gamma_mem_difference,separator_mem_difference_of_countermodel hi hg _ diagonalFormula_sigma fail,
    generalizedPigeonhole_randomness_incomparable.2.2⟩

/-- IΣ₁ with generalized pigeonhole for Σ₂ formulas and the first-order consequences of RCA₀
with relative 2-randomness are incomparable. Each theory proves an arithmetic sentence
that the other fails to prove. -/
theorem Ordinary.generalizedPigeonhole_randomness_incomparable_diagonal :
    Ordinary.translate OracleMultitape.gammaSentence.{0} ∈ Ordinary.G \ Ordinary.H ∧
    Ordinary.translate (SeparatorSyntax.sentence diagonalFormula) ∈ Ordinary.H \ Ordinary.G ∧
    (¬ Ordinary.G ⊆ Ordinary.H) ∧ (¬ Ordinary.H ⊆ Ordinary.G) := by
  obtain ⟨g,s,_⟩ := FirstOrderComparison.generalizedPigeonhole_randomness_incomparable_diagonal
  exact ⟨⟨(Ordinary.translate_mem_g _).mpr g.1,fun h ↦ g.2 ((Ordinary.translate_mem_h _).mp h)⟩,
    ⟨(Ordinary.translate_mem_h _).mpr s.1,fun h ↦ s.2 ((Ordinary.translate_mem_g _).mp h)⟩,
    Ordinary.generalizedPigeonhole_randomness_incomparable.2.2⟩

end Pigeonhole_Principle.FirstOrderComparison
