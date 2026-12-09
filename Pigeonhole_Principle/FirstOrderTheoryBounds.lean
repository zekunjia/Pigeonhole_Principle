module

public import Pigeonhole_Principle.RelativeRandomnessExpansion
public import Pigeonhole_Principle.TheoryComparison
public import Pigeonhole_Principle.CountableElementaryTransfer
public import Pigeonhole_Principle.CardinalitySentenceSyntax
public import Pigeonhole_Principle.SeparatorCardinality

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderComparison

open ExpArith FirstOrderProof Randomness

def CBase : Theory := ISigmaTheory 1 ∪ CARDTheory.{0} 2
def WBase : Theory := ISigmaTheory 1 ∪ WPHPTheory.{0} 2
/-- The first-order consequences of IΣ₁ with the cardinality principle for Σ₂ formulas. -/
def C : Set (FOFormula 0) := Cn CBase
/-- The first-order consequences of IΣ₁ with the weak pigeonhole principle for Σ₂ formulas. -/
def W : Set (FOFormula 0) := Cn WBase

theorem models_C_iff {M : Type} [ExpArith M] :
    ModelsTheory CBase M ↔ ModelsFirstOrderISigma 1 M ∧ ModelsCARD 2 M := by
  constructor
  · intro h
    have hi : ModelsFirstOrderISigma 1 M := (modelsISigmaTheory_iff 1 M).mp (fun φ hφ ↦ h φ (Or.inl hφ))
    exact ⟨hi,(modelsCARDTheory_iff ((modelsFirstOrderISigma_iff 0 M).mp hi.zero) 2).mp
      (fun φ hφ ↦ h φ (Or.inr hφ))⟩
  · rintro ⟨hi,hc⟩ φ (hφ|hφ)
    · exact (modelsISigmaTheory_iff 1 M).mpr hi _ hφ
    · exact (modelsCARDTheory_iff ((modelsFirstOrderISigma_iff 0 M).mp hi.zero) 2).mpr hc _ hφ

theorem models_W_iff {M : Type} [ExpArith M] :
    ModelsTheory WBase M ↔ ModelsFirstOrderISigma 1 M ∧ ModelsWPHP 2 M := by
  constructor
  · intro h
    have hi : ModelsFirstOrderISigma 1 M := (modelsISigmaTheory_iff 1 M).mp (fun φ hφ ↦ h φ (Or.inl hφ))
    exact ⟨hi,(modelsWPHPTheory_iff ((modelsFirstOrderISigma_iff 0 M).mp hi.zero) 2).mp
      (fun φ hφ ↦ h φ (Or.inr hφ))⟩
  · rintro ⟨hi,hw⟩ φ (hφ|hφ)
    · exact (modelsISigmaTheory_iff 1 M).mpr hi _ hφ
    · exact (modelsWPHPTheory_iff ((modelsFirstOrderISigma_iff 0 M).mp hi.zero) 2).mpr hw _ hφ

theorem c_subset_g : C ⊆ G := by
  intro φ h
  apply FoundationBridge.calculusProvable_of_semantic (fun _ hz ↦ Or.inl (Or.inl hz))
  intro M _ hm
  obtain ⟨hi,hg⟩ := modelsGPHPBaseTheory_iff.mp hm
  exact FoundationBridge.calculusProvable_sound h (models_C_iff.mpr ⟨hi,modelsCARD_of_gphp hg⟩)

theorem g_subset_w : G ⊆ W := by
  intro φ h
  apply FoundationBridge.calculusProvable_of_semantic (fun _ hz ↦ Or.inl (Or.inl hz))
  intro M _ hm
  obtain ⟨hi,hw⟩ := models_W_iff.mp hm
  exact FoundationBridge.calculusProvable_sound h (modelsGPHPBaseTheory_iff.mpr ⟨hi,modelsGPHP_of_wphp hw⟩)

theorem c_subset_h : C ⊆ H := by
  intro φ h
  apply HenkinBridge.calculusProvable_of_semantic SecondOrderProof.arithmeticTheory_subset_rca0RAN
  intro M _ S hm
  obtain ⟨rca,ran⟩ := (SecondOrderProof.modelsRCA0RANTheory_iff S).mp hm
  have hi : ModelsFirstOrderISigma 1 M := ModelsOracleISigma.firstOrder
    (oracleISigma_of_rca0 rca (ModelsDelta1CA.empty_mem rca.1.2))
  exact FoundationBridge.calculusProvable_sound h (models_C_iff.mpr
    ⟨hi,modelsCARD_of_separators hi (randomness_implies_separators rca ran)⟩)

theorem h_subset_w : H ⊆ W := by
  intro φ h
  apply FoundationBridge.calculusProvable_of_semantic (fun _ hz ↦ Or.inl (Or.inl hz))
  intro M _ hm
  obtain ⟨N,arith,e,he,hc,_⟩ := exists_countable_elementary_submodel (0:M)
  let _ : ExpArith N := arith
  let _ : Countable N := hc
  obtain ⟨hi,hw⟩ := (models_W_iff (M := N)).mp (fun ψ hψ ↦ (he.sentence_iff ψ).mpr (hm _ hψ))
  obtain ⟨S,_,rca,ran⟩ := HalfMeasureTrees.wphp_random_expansion hi hw
  apply (he.sentence_iff φ).mp
  exact HenkinBridge.calculusProvable_sound h ((SecondOrderProof.modelsRCA0RANTheory_iff S).mpr ⟨rca,ran⟩)

/-- Over IΣ₁, both generalized pigeonhole for Σ₂ formulas and the first-order consequences of
RCA₀ with relative 2-randomness lie between the Σ₂ cardinality and weak pigeonhole
theories. -/
theorem cardinality_and_weakPigeonhole_bound_first_order_theories : (C ⊆ H ∧ H ⊆ W) ∧ (C ⊆ G ∧ G ⊆ W) :=
  ⟨⟨c_subset_h,h_subset_w⟩,c_subset_g,g_subset_w⟩

end Pigeonhole_Principle.FirstOrderComparison
