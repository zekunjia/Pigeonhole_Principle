module

public import Pigeonhole_Principle.OrdinaryHenkinCompletenessBridge
public import Pigeonhole_Principle.OrdinarySecondOrderTranslation
public import Pigeonhole_Principle.RandomnessSeparator

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open SecondOrderProof OrdinaryRelative

noncomputable def SeparatorTheory : SecondOrderProof.Theory :=
  {σ | ∃ φ : FOFormula 4, φ.IsSigma 2 ∧ σ = ordinarySeparatorSentence.{0} φ}

theorem separatorTheory_isOrdinary {σ : Formula 0 0} (hσ : σ ∈ SeparatorTheory) :
    SecondOrderIsOrdinary σ := by
  obtain ⟨φ, _, rfl⟩ := hσ
  exact ordinarySeparatorSentence_isOrdinary φ

/-- RCA₀ with relative 2-randomness proves that no Σ₂-definable family of partial injections
[0, 2^(2j+1)) → [0, 2^j) is total for cofinally many j. -/
theorem randomness_proves_separator_sentence (φ : FOFormula 4) (hφ : φ.IsSigma 2) :
    CalculusProvable OrdinaryRCA0RANTheory.{0} (ordinarySeparatorSentence.{0} φ) := by
  apply calculusProvable_of_semantic ordinaryBaseTheory_subset_rca0RAN
    (fun _ h ↦ ordinaryRCA0RANTheory_isOrdinary h) (ordinarySeparatorSentence_isOrdinary φ)
  intro M _ 𝒮 hI hM
  obtain ⟨hR, hRandom⟩ := (modelsOrdinaryRCA0RANTheory_iff hI 𝒮).mp hM
  apply (holds_ordinarySeparatorSentence hI φ 𝒮).mpr
  exact Randomness.separator_sentence_of_randomness hR
    ((OracleMultitape.modelsRAN_iff_arithmetic hR).mp hRandom) φ hφ

theorem randomness_proves_separator_theory :
    CalculusProvesTheory OrdinaryRCA0RANTheory.{0} SeparatorTheory := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact randomness_proves_separator_sentence φ hφ

end Pigeonhole_Principle.OrdinaryHenkinBridge
