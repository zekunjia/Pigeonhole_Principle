module

public import Pigeonhole_Principle.OrdinaryHenkinSoundnessBridge
public import Pigeonhole_Principle.OrdinarySecondOrderTranslation
public import Pigeonhole_Principle.HenkinSoundnessBridge

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open SecondOrderProof OrdinaryRelative

theorem calculusProvable_rca0_iff (φ : Formula 0 0) :
    CalculusProvable OrdinaryRCA0Theory (ordinarySecondOrder.{0} φ) ↔
      HenkinBridge.CalculusProvable RCA0Theory φ := by
  constructor
  · intro h
    apply HenkinBridge.calculusProvable_of_semantic arithmeticTheory_subset_rca0
    intro M _ 𝒮 hM
    have hR := (modelsRCA0Theory_iff 𝒮).mp hM
    have hI : ModelsFirstOrderISigma 1 M := (modelsFirstOrderISigma_iff 1 M).mpr
      (modelsISigma_restrict_sets hR.2 (Set.empty_subset _))
    apply (holds_ordinarySecondOrder hI φ Fin.elim0 Fin.elim0 𝒮).mp
    exact calculusProvable_sound h (fun _ hψ ↦ ordinaryRCA0Theory_isOrdinary hψ)
      (ordinarySecondOrder_isOrdinary φ) ((modelsOrdinaryRCA0Theory_iff_rca0 hI 𝒮).mpr hR)
  · intro h
    apply calculusProvable_of_semantic ordinaryBaseTheory_subset
      (fun _ hψ ↦ ordinaryRCA0Theory_isOrdinary hψ) (ordinarySecondOrder_isOrdinary φ)
    intro M _ 𝒮 hI hM
    have hR := (modelsOrdinaryRCA0Theory_iff_rca0 hI 𝒮).mp hM
    apply (holds_ordinarySecondOrder hI φ Fin.elim0 Fin.elim0 𝒮).mpr
    exact HenkinBridge.calculusProvable_sound h ((modelsRCA0Theory_iff 𝒮).mpr hR)

theorem calculusProvable_rca0RAN_iff (φ : Formula 0 0) :
    CalculusProvable OrdinaryRCA0RANTheory.{0} (ordinarySecondOrder.{0} φ) ↔
      HenkinBridge.CalculusProvable RCA0RANTheory.{0} φ := by
  constructor
  · intro h
    apply HenkinBridge.calculusProvable_of_semantic arithmeticTheory_subset_rca0RAN
    intro M _ 𝒮 hM
    obtain ⟨hR, hRandom⟩ := (modelsRCA0RANTheory_iff 𝒮).mp hM
    have hI : ModelsFirstOrderISigma 1 M := (modelsFirstOrderISigma_iff 1 M).mpr
      (modelsISigma_restrict_sets hR.2 (Set.empty_subset _))
    apply (holds_ordinarySecondOrder hI φ Fin.elim0 Fin.elim0 𝒮).mp
    exact calculusProvable_sound h (fun _ hψ ↦ ordinaryRCA0RANTheory_isOrdinary hψ)
      (ordinarySecondOrder_isOrdinary φ) ((modelsOrdinaryRCA0RANTheory_iff hI 𝒮).mpr
        ⟨hR, (OracleMultitape.modelsRAN_iff_arithmetic hR).mpr hRandom⟩)
  · intro h
    apply calculusProvable_of_semantic ordinaryBaseTheory_subset_rca0RAN
      (fun _ hψ ↦ ordinaryRCA0RANTheory_isOrdinary hψ) (ordinarySecondOrder_isOrdinary φ)
    intro M _ 𝒮 hI hM
    obtain ⟨hR, hRandom⟩ := (modelsOrdinaryRCA0RANTheory_iff hI 𝒮).mp hM
    apply (holds_ordinarySecondOrder hI φ Fin.elim0 Fin.elim0 𝒮).mpr
    exact HenkinBridge.calculusProvable_sound h ((modelsRCA0RANTheory_iff 𝒮).mpr
      ⟨hR, (OracleMultitape.modelsRAN_iff_arithmetic hR).mp hRandom⟩)

end Pigeonhole_Principle.OrdinaryHenkinBridge
