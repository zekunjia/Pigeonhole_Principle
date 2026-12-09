module

public import Pigeonhole_Principle.FoundationCompletenessBridge
public import Pigeonhole_Principle.GPHPSentenceSyntax
public import Pigeonhole_Principle.UniversalGraphSentence

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

def GPHPBaseTheory : Theory := ISigmaTheory 1 ∪ GPHPTheory.{u} 2

noncomputable def GammaBaseTheory : Theory := ISigmaTheory 1 ∪ {Randomness.gammaSentence.{u}}

theorem modelsGPHPBaseTheory_iff {M : Type u} [ExpArith M] :
    ModelsTheory GPHPBaseTheory.{u} M ↔
      ModelsFirstOrderISigma 1 M ∧ ModelsGPHP 2 M := by
  constructor
  · intro h
    have hI : ModelsFirstOrderISigma 1 M :=
      (modelsISigmaTheory_iff 1 M).mp (fun φ hφ ↦ h φ (Or.inl hφ))
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    exact ⟨hI, (modelsGPHPTheory_iff hI0 2).mp (fun φ hφ ↦ h φ (Or.inr hφ))⟩
  · rintro ⟨hI, hG⟩ φ (hφ | hφ)
    · exact (modelsISigmaTheory_iff 1 M).mpr hI φ hφ
    · have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
      exact (modelsGPHPTheory_iff hI0 2).mpr hG φ hφ

theorem modelsGammaBaseTheory_iff {M : Type u} [ExpArith M] :
    ModelsTheory GammaBaseTheory.{u} M ↔
      ModelsFirstOrderISigma 1 M ∧
        FOHolds Randomness.gammaSentence.{u} (Fin.elim0 : Fin 0 → M) := by
  constructor
  · intro h
    exact ⟨(modelsISigmaTheory_iff 1 M).mp (fun φ hφ ↦ h φ (Or.inl hφ)),
      h _ (Or.inr (Set.mem_singleton _))⟩
  · rintro ⟨hI, hΓ⟩ φ (hφ | hφ)
    · exact (modelsISigmaTheory_iff 1 M).mpr hI φ hφ
    · have he : φ = Randomness.gammaSentence.{u} := Set.mem_singleton_iff.mp hφ
      simpa only [he] using hΓ

end Pigeonhole_Principle.FirstOrderProof

namespace Pigeonhole_Principle.FoundationBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof

theorem translated_provesTheory {T U : FirstOrderProof.Theory}
    (h : CalculusProvesTheory T U) : translatedTheory T ⊢* translatedTheory U := by
  rintro ψ (⟨φ, hφ, rfl⟩ | hψ)
  · exact h φ hφ
  · exact Entailment.by_axm (Or.inr hψ)

theorem deductiveClosure_eq_of_mutual {T U : FirstOrderProof.Theory}
    (hTU : CalculusProvesTheory T U) (hUT : CalculusProvesTheory U T) :
    (translatedTheory T).theory = (translatedTheory U).theory := by
  ext ψ
  change (translatedTheory T ⊢ ψ) ↔ (translatedTheory U ⊢ ψ)
  exact ⟨FFL.FirstOrder.Theory.Proof.cut (translated_provesTheory hUT),
    FFL.FirstOrder.Theory.Proof.cut (translated_provesTheory hTU)⟩

theorem gammaTheory_proves_gphpTheory :
    CalculusProvesTheory GammaBaseTheory.{0} GPHPBaseTheory.{0} := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hM
  obtain ⟨hI, hΓ⟩ := modelsGammaBaseTheory_iff.mp hM
  exact modelsGPHPBaseTheory_iff.mpr ⟨hI, (Randomness.gammaSentence_iff_gphp hI).mp hΓ⟩

theorem gphpTheory_proves_gammaTheory :
    CalculusProvesTheory GPHPBaseTheory.{0} GammaBaseTheory.{0} := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hM
  obtain ⟨hI, hG⟩ := modelsGPHPBaseTheory_iff.mp hM
  exact modelsGammaBaseTheory_iff.mpr ⟨hI, (Randomness.gammaSentence_iff_gphp hI).mpr hG⟩

theorem gamma_theory_closure_eq_generalizedPigeonhole :
    (translatedTheory GammaBaseTheory.{0}).theory =
      (translatedTheory GPHPBaseTheory.{0}).theory :=
  deductiveClosure_eq_of_mutual gammaTheory_proves_gphpTheory gphpTheory_proves_gammaTheory

theorem gamma_provable_from_gphp :
    CalculusProvable GPHPBaseTheory.{0} Randomness.gammaSentence.{0} :=
  gphpTheory_proves_gammaTheory _ (Or.inr (Set.mem_singleton _))

theorem gamma_provable_iff_generalizedPigeonhole_provable (φ : FOFormula 0) :
    CalculusProvable GammaBaseTheory.{0} φ ↔ CalculusProvable GPHPBaseTheory.{0} φ := by
  have h := Set.ext_iff.mp gamma_theory_closure_eq_generalizedPigeonhole (translateFormula φ)
  exact h

end Pigeonhole_Principle.FoundationBridge
