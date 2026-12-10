module

public import Pigeonhole_Principle.ADRTreeMeasure
public import Pigeonhole_Principle.DiagonalWitness
public import Pigeonhole_Principle.OrdinaryHalfMeasureConservativity

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.ADR

open Randomness OrdinaryRelative SecondOrderProof

universe u

/-- Every set in the second-order domain has an ADR 2-random set relative to it. -/
def ModelsRAN (M : Type*) [ExpArith M] (S : Set (Set M)) : Prop :=
  ∀ Z ∈ S, ∃ Y ∈ S, Random Y Z

theorem modelsRAN_iff_source {M : Type u} [ExpArith M] {S : Set (Set M)}
    (rca : ModelsRCA0 M S) : ModelsRAN M S ↔ Randomness.ModelsRAN M S := by
  constructor
  · intro ran Z hZ
    obtain ⟨Y,hY,random⟩ := ran Z hZ
    exact ⟨Y,hY,random_implies_source rca hY hZ random⟩
  · intro ran Z hZ
    obtain ⟨Y,hY,random⟩ := ran Z hZ
    exact ⟨Y,hY,source_implies_random rca hY hZ random⟩

/-- The existing checked randomness sentence also expresses the ADR existence principle. -/
theorem holds_ranSentence {M : Type u} [ExpArith M] {S : Set (Set M)}
    (rca : ModelsRCA0 M S) :
    SecondOrderProof.ranSentence.{u}.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 S ↔
      ModelsRAN M S :=
  (SecondOrderProof.holds_ranSentence rca).trans (modelsRAN_iff_source rca).symm

theorem modelsRCA0RANTheory_iff {M : Type u} [ExpArith M] (S : Set (Set M)) :
    ModelsTheory SecondOrderProof.RCA0RANTheory.{u} M S ↔
      ModelsRCA0 M S ∧ ModelsRAN M S := by
  constructor
  · intro h
    obtain ⟨rca,ran⟩ := (SecondOrderProof.modelsRCA0RANTheory_iff S).mp h
    exact ⟨rca,(modelsRAN_iff_source rca).mpr ran⟩
  · rintro ⟨rca,ran⟩
    exact (SecondOrderProof.modelsRCA0RANTheory_iff S).mpr
      ⟨rca,(modelsRAN_iff_source rca).mp ran⟩

/-- The ordinary-language randomness sentence represents ADR randomness over RCA₀. -/
theorem holds_ordinaryRanSentence {M : Type u} [ExpArith M] {S : Set (Set M)}
    (rca : ModelsRCA0 M S) :
    OrdinaryRelative.ordinaryRanSentence.{u}.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 S ↔
      ModelsRAN M S :=
  (OrdinaryRelative.holds_ordinaryRanSentence rca).trans (modelsRAN_iff_source rca).symm

theorem modelsOrdinaryRCA0RANTheory_iff {M : Type u} [ExpArith M]
    (hi : ModelsFirstOrderISigma 1 M) (S : Set (Set M)) :
    ModelsTheory OrdinaryRCA0RANTheory.{u} M S ↔ ModelsRCA0 M S ∧ ModelsRAN M S := by
  constructor
  · intro h
    obtain ⟨rca,ran⟩ := (OrdinaryRelative.modelsOrdinaryRCA0RANTheory_iff hi S).mp h
    exact ⟨rca,(modelsRAN_iff_source rca).mpr
      ((OracleMultitape.modelsRAN_iff_arithmetic rca).mp ran)⟩
  · rintro ⟨rca,ran⟩
    exact (OrdinaryRelative.modelsOrdinaryRCA0RANTheory_iff hi S).mpr
      ⟨rca,(OracleMultitape.modelsRAN_iff_arithmetic rca).mpr
        ((modelsRAN_iff_source rca).mp ran)⟩

/-- A countable ADR randomness model fails both generalized and weak pigeonhole for Σ₂
formulas. A single formula, with varying parameters, injects every initial segment into one
bounded interval. -/
theorem exists_model_without_generalizedPigeonhole_and_weakPigeonhole :
    ∃ (K : Type) (arith : ExpArith K), let _ := arith
      Countable K ∧ ModelsFirstOrderISigma 1 K ∧ ∃ (c : K) (S : Set (Set K)),
        S.Countable ∧ ModelsRCA0 K S ∧ ModelsRAN K S ∧
        (∀ y : K, ∃ p, FormulaInjection universalGraphFormula.{0} ![p] y c) ∧
        ¬FOHolds gammaSentence.{0} (Fin.elim0 : Fin 0 → K) ∧
        ¬ModelsGPHP 2 K ∧ ¬ModelsWPHP 2 K := by
  obtain ⟨K,arith,h⟩ := Randomness.exists_randomness_model_without_generalizedPigeonhole
  let _ : ExpArith K := arith
  obtain ⟨countable,hi,c,S,countableS,rca,ran,_,injections,noGamma,noGPHP⟩ := h
  exact ⟨K,arith,countable,hi,c,S,countableS,rca,(modelsRAN_iff_source rca).mpr ran,
    injections,noGamma,noGPHP,fun wphp ↦ noGPHP (modelsGPHP_of_wphp wphp)⟩

theorem separator_sentence_of_randomness {M : Type u} [ExpArith M] {S : Set (Set M)}
    (rca : ModelsRCA0 M S) (ran : ModelsRAN M S) (φ : FOFormula 4) (hφ : φ.IsSigma 2) :
    FOHolds (SeparatorSyntax.sentence φ) (Fin.elim0 : Fin 0 → M) :=
  Randomness.separator_sentence_of_randomness rca ((modelsRAN_iff_source rca).mp ran) φ hφ

theorem halfWWKL_implies_RAN {M : Type u} [ExpArith M] {S : Set (Set M)}
    (rca : ModelsRCA0 M S) (half : ModelsHalfWWKL M S) : ModelsRAN M S :=
  (modelsRAN_iff_source rca).mpr (HalfMeasureTrees.halfWWKL_implies_RAN rca half)

/-- Ordinary first-order sentences valid in every RCA₀ model satisfying ADR relative
2-randomness. The definition uses ADR's semantic predicate, independently of the existing
syntactic randomness sentence. -/
def firstOrderConsequences : Set FirstOrderComparison.Ordinary.Sentence :=
  {φ | ∀ (M : Type) [ExpArith M] (S : Set (Set M)),
    ModelsRCA0 M S → ModelsRAN M S → FOHolds φ.val (Fin.elim0 : Fin 0 → M)}

/-- Soundness, completeness, and the model-class equivalence identify ADR's semantic
first-order consequences with the checked ordinary-language proof theory. -/
theorem firstOrderConsequences_eq : firstOrderConsequences = FirstOrderComparison.Ordinary.H := by
  ext φ
  change (∀ (M : Type) [ExpArith M] (S : Set (Set M)),
      ModelsRCA0 M S → ModelsRAN M S → FOHolds φ.val (Fin.elim0 : Fin 0 → M)) ↔
    OrdinaryHenkinBridge.CalculusProvable OrdinaryRCA0RANTheory.{0} (.arith φ.val)
  constructor
  · intro h
    apply OrdinaryHenkinBridge.calculusProvable_of_semantic ordinaryBaseTheory_subset_rca0RAN
      (fun _ ax ↦ ordinaryRCA0RANTheory_isOrdinary ax)
      (show SecondOrderIsOrdinary (.arith φ.val) from φ.property)
    intro M _ S hi hm
    obtain ⟨rca,ran⟩ := (modelsOrdinaryRCA0RANTheory_iff hi S).mp hm
    exact h M S rca ran
  · intro h M _ S rca ran
    have hi : ModelsFirstOrderISigma 1 M := ModelsOracleISigma.firstOrder
      (oracleISigma_of_rca0 rca (ModelsDelta1CA.empty_mem rca.1.2))
    exact OrdinaryHenkinBridge.calculusProvable_sound h
      (fun _ ax ↦ ordinaryRCA0RANTheory_isOrdinary ax)
      (show SecondOrderIsOrdinary (.arith φ.val) from φ.property)
      ((modelsOrdinaryRCA0RANTheory_iff hi S).mpr ⟨rca,ran⟩)

open FirstOrderComparison.Ordinary in
/-- The diagonal separator is an ADR consequence that generalized pigeonhole does not prove. -/
theorem diagonal_separator_consequence_and_not_provable :
    translate (SeparatorSyntax.sentence SeparatorDiagonal.diagonalFormula) ∈
        firstOrderConsequences ∧
      ¬OrdinaryHenkinBridge.CalculusProvable OrdinaryHenkinBridge.GPHPBaseTheory
        (ordinarySeparatorSentence.{0} SeparatorDiagonal.diagonalFormula) := by
  have h := FirstOrderComparison.Ordinary.generalizedPigeonhole_randomness_incomparable_diagonal.2.1
  refine ⟨?_,h.2⟩
  rw [firstOrderConsequences_eq]
  exact h.1

open FirstOrderComparison.Ordinary in
/-- A fixed weak pigeonhole instance is not an ADR first-order consequence. -/
theorem fixed_wphp_not_consequence :
    translate (FirstOrderProof.WPHPSentences.sentence.{0} universalGraphFormula.{0}) ∉
      firstOrderConsequences := by
  rw [firstOrderConsequences_eq]
  exact fixed_wphp_not_mem_h

open FirstOrderComparison.Ordinary in
/-- The ADR first-order theory and IΣ₁ with generalized pigeonhole for Σ₂ formulas are
incomparable, witnessed by the fixed generalized pigeonhole and diagonal separator sentences. -/
theorem generalizedPigeonhole_randomness_incomparable :
    translate OracleMultitape.gammaSentence.{0} ∈ G \ firstOrderConsequences ∧
      translate (SeparatorSyntax.sentence SeparatorDiagonal.diagonalFormula) ∈
        firstOrderConsequences \ G ∧
      (¬G ⊆ firstOrderConsequences) ∧ (¬firstOrderConsequences ⊆ G) := by
  rw [firstOrderConsequences_eq]
  exact FirstOrderComparison.Ordinary.generalizedPigeonhole_randomness_incomparable_diagonal

open FirstOrderComparison.Ordinary in
/-- ADR's first-order consequences lie strictly between cardinality and weak pigeonhole. -/
theorem strict_firstOrder_bounds :
    C ⊂ firstOrderConsequences ∧ firstOrderConsequences ⊂ W := by
  rw [firstOrderConsequences_eq]
  exact strict_theory_bounds_and_incomparability.1

open FirstOrderComparison.Ordinary in
theorem strictly_below_halfWWKL : firstOrderConsequences ⊂ halfConsequences := by
  rw [halfWWKL_first_order]
  exact strict_firstOrder_bounds.2

end Pigeonhole_Principle.HalfMeasureTrees.ADR
