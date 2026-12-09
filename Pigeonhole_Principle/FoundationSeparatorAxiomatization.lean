module

public import Pigeonhole_Principle.FoundationGammaAxiomatization
public import Pigeonhole_Principle.CardinalitySentenceSyntax
public import Pigeonhole_Principle.SeparatorCardinality

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

open Randomness

universe u

def SeparatorTheory : Theory :=
  {σ | ∃ φ : FOFormula 4, φ.IsSigma 2 ∧ σ = SeparatorSyntax.sentence φ}

def SeparatorBaseTheory : Theory := ISigmaTheory 1 ∪ SeparatorTheory

noncomputable def FiniteSeparatorBaseTheory : Theory :=
  ISigmaTheory 1 ∪ {SeparatorSyntax.sentence universalSeparatorFormula.{u}}

theorem modelsSeparatorTheory_iff {M : Type u} [ExpArith M] :
    ModelsTheory SeparatorTheory M ↔ ModelsSeparators M := by
  constructor
  · intro h φ hφ
    exact (SeparatorSyntax.sentence_iff φ).mp (h _ ⟨φ, hφ, rfl⟩)
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact (SeparatorSyntax.sentence_iff φ).mpr (h φ hφ)

theorem modelsSeparatorBaseTheory_iff {M : Type u} [ExpArith M] :
    ModelsTheory SeparatorBaseTheory M ↔
      ModelsFirstOrderISigma 1 M ∧ ModelsSeparators M := by
  constructor
  · intro h
    exact ⟨(modelsISigmaTheory_iff 1 M).mp (fun φ hφ ↦ h φ (Or.inl hφ)),
      modelsSeparatorTheory_iff.mp (fun φ hφ ↦ h φ (Or.inr hφ))⟩
  · rintro ⟨hI, hSep⟩ φ (hφ | hφ)
    · exact (modelsISigmaTheory_iff 1 M).mpr hI φ hφ
    · exact modelsSeparatorTheory_iff.mpr hSep φ hφ

theorem modelsFiniteSeparatorBaseTheory_iff {M : Type u} [ExpArith M] :
    ModelsTheory FiniteSeparatorBaseTheory.{u} M ↔
      ModelsFirstOrderISigma 1 M ∧ Sep universalSeparatorFormula.{u} M := by
  constructor
  · intro h
    exact ⟨(modelsISigmaTheory_iff 1 M).mp (fun φ hφ ↦ h φ (Or.inl hφ)),
      (SeparatorSyntax.sentence_iff _).mp (h _ (Or.inr rfl))⟩
  · rintro ⟨hI, hSep⟩ φ (hφ | hφ)
    · exact (modelsISigmaTheory_iff 1 M).mpr hI φ hφ
    · obtain rfl := Set.mem_singleton_iff.mp hφ
      exact (SeparatorSyntax.sentence_iff _).mpr hSep

end Pigeonhole_Principle.FirstOrderProof

namespace Pigeonhole_Principle.FoundationBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof Pigeonhole_Principle.Randomness

theorem finiteSeparator_proves_separatorScheme :
    CalculusProvesTheory FiniteSeparatorBaseTheory.{0} SeparatorBaseTheory := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hM
  obtain ⟨hI, hSep⟩ := modelsFiniteSeparatorBaseTheory_iff.mp hM
  exact modelsSeparatorBaseTheory_iff.mpr
    ⟨hI, (universalSeparator_iff_allSeparators hI).mp hSep⟩

theorem separatorScheme_proves_finiteSeparator :
    CalculusProvesTheory SeparatorBaseTheory FiniteSeparatorBaseTheory.{0} := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hM
  obtain ⟨hI, hSep⟩ := modelsSeparatorBaseTheory_iff.mp hM
  exact modelsFiniteSeparatorBaseTheory_iff.mpr
    ⟨hI, (universalSeparator_iff_allSeparators hI).mpr hSep⟩

theorem universal_separator_theory_closure_eq_separator_theory :
    (translatedTheory FiniteSeparatorBaseTheory.{0}).theory =
      (translatedTheory SeparatorBaseTheory).theory :=
  deductiveClosure_eq_of_mutual finiteSeparator_proves_separatorScheme
    separatorScheme_proves_finiteSeparator

theorem universal_separator_provable_iff_separator_theory_provable (φ : FOFormula 0) :
    CalculusProvable FiniteSeparatorBaseTheory.{0} φ ↔
      CalculusProvable SeparatorBaseTheory φ :=
  Set.ext_iff.mp universal_separator_theory_closure_eq_separator_theory (translateFormula φ)

theorem separator_theory_proves_cardinality :
    CalculusProvesTheory SeparatorBaseTheory (CARDTheory.{0} 2) := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hM
  obtain ⟨hI, hSep⟩ := modelsSeparatorBaseTheory_iff.mp hM
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact (modelsCARDTheory_iff hI0 2).mpr (modelsCARD_of_separators hI hSep)

theorem finiteSeparator_proves_cardinality :
    CalculusProvesTheory FiniteSeparatorBaseTheory.{0} (CARDTheory.{0} 2) := by
  intro φ hφ
  exact (universal_separator_provable_iff_separator_theory_provable φ).mpr
    (separator_theory_proves_cardinality φ hφ)

end Pigeonhole_Principle.FoundationBridge
