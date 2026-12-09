module

public import Pigeonhole_Principle.HenkinCompletenessBridge
public import Pigeonhole_Principle.SecondOrderRandomnessTheory
public import Pigeonhole_Principle.RandomnessSeparator

@[expose] public section

namespace Pigeonhole_Principle.HenkinBridge

open SecondOrderProof Randomness

def SeparatorTheory : SecondOrderProof.Theory :=
  {σ | ∃ φ : FOFormula 4, φ.IsSigma 2 ∧ σ = .arith (SeparatorSyntax.sentence φ)}

theorem randomness_proves_separator_sentence (φ : FOFormula 4) (hφ : φ.IsSigma 2) :
    CalculusProvable RCA0RANTheory.{0} (.arith (SeparatorSyntax.sentence φ)) := by
  apply calculusProvable_of_semantic arithmeticTheory_subset_rca0RAN
  intro M _ 𝒮 hM
  obtain ⟨hR, hRandom⟩ := (modelsRCA0RANTheory_iff 𝒮).mp hM
  exact Randomness.separator_sentence_of_randomness hR hRandom φ hφ

theorem randomness_proves_separator_theory :
    CalculusProvesTheory RCA0RANTheory.{0} SeparatorTheory := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact randomness_proves_separator_sentence φ hφ

end Pigeonhole_Principle.HenkinBridge
