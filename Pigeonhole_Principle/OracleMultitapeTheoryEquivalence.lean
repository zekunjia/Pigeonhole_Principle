module

public import Pigeonhole_Principle.OracleMultitapeUniversalGraph
public import Pigeonhole_Principle.FoundationGammaAxiomatization
public import Pigeonhole_Principle.HenkinRandomnessSeparator

@[expose] public section

namespace Pigeonhole_Principle.SecondOrderProof

universe u

theorem holds_ranSentence_multitape {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hR : ModelsRCA0 M 𝒮) :
    ranSentence.{u}.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      OracleMultitape.ModelsRAN M 𝒮 :=
  (holds_ranSentence hR).trans (OracleMultitape.modelsRAN_iff_arithmetic hR).symm

theorem modelsRCA0RANTheory_iff_multitape {M : Type u} [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsTheory RCA0RANTheory.{u} M 𝒮 ↔
      ModelsRCA0 M 𝒮 ∧ OracleMultitape.ModelsRAN M 𝒮 := by
  rw [modelsRCA0RANTheory_iff]
  exact and_congr_right fun hR ↦ (OracleMultitape.modelsRAN_iff_arithmetic hR).symm

end Pigeonhole_Principle.SecondOrderProof

namespace Pigeonhole_Principle.FirstOrderProof

universe u

noncomputable def MultitapeGammaBaseTheory : Theory :=
  ISigmaTheory 1 ∪ {OracleMultitape.gammaSentence.{u}}

theorem modelsMultitapeGammaBaseTheory_iff {M : Type u} [ExpArith M] :
    ModelsTheory MultitapeGammaBaseTheory.{u} M ↔
      ModelsFirstOrderISigma 1 M ∧ ModelsGPHP 2 M := by
  constructor
  · intro h
    have hI : ModelsFirstOrderISigma 1 M :=
      (modelsISigmaTheory_iff 1 M).mp (fun φ hφ ↦ h φ (Or.inl hφ))
    exact ⟨hI, (OracleMultitape.gammaSentence_iff_gphp hI).mp
      (h _ (Or.inr (Set.mem_singleton _)))⟩
  · rintro ⟨hI, hG⟩ φ (hφ | hφ)
    · exact (modelsISigmaTheory_iff 1 M).mpr hI φ hφ
    · have he : φ = OracleMultitape.gammaSentence.{u} := Set.mem_singleton_iff.mp hφ
      simpa only [he] using (OracleMultitape.gammaSentence_iff_gphp hI).mpr hG

end Pigeonhole_Principle.FirstOrderProof

namespace Pigeonhole_Principle.FoundationBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof

theorem multitapeGamma_proves_gphpTheory :
    CalculusProvesTheory MultitapeGammaBaseTheory.{0} GPHPBaseTheory.{0} := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hM
  exact modelsGPHPBaseTheory_iff.mpr (modelsMultitapeGammaBaseTheory_iff.mp hM)

theorem gphpTheory_proves_multitapeGamma :
    CalculusProvesTheory GPHPBaseTheory.{0} MultitapeGammaBaseTheory.{0} := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hM
  exact modelsMultitapeGammaBaseTheory_iff.mpr (modelsGPHPBaseTheory_iff.mp hM)

theorem multitape_gamma_theory_closure_eq_generalizedPigeonhole :
    (translatedTheory MultitapeGammaBaseTheory.{0}).theory =
      (translatedTheory GPHPBaseTheory.{0}).theory :=
  deductiveClosure_eq_of_mutual multitapeGamma_proves_gphpTheory gphpTheory_proves_multitapeGamma

theorem multitape_gamma_provable_iff_generalizedPigeonhole_provable (φ : FOFormula 0) :
    CalculusProvable MultitapeGammaBaseTheory.{0} φ ↔ CalculusProvable GPHPBaseTheory.{0} φ := by
  exact Set.ext_iff.mp multitape_gamma_theory_closure_eq_generalizedPigeonhole (translateFormula φ)

end Pigeonhole_Principle.FoundationBridge

namespace Pigeonhole_Principle.OracleMultitape

universe u

theorem randomness_implies_separators {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hR : ModelsRCA0 M 𝒮) (hRan : ModelsRAN M 𝒮) : Randomness.ModelsSeparators M :=
  Randomness.randomness_implies_separators hR ((modelsRAN_iff_arithmetic hR).mp hRan)

end Pigeonhole_Principle.OracleMultitape
