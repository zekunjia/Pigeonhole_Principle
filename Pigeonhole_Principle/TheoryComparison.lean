module

public import Pigeonhole_Principle.RandomCountermodel
public import Pigeonhole_Principle.SeparatorCountermodelReduction
public import Pigeonhole_Principle.OrdinaryDeductiveClosures

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderComparison

open Randomness FirstOrderProof

def Cn (T : FirstOrderProof.Theory) : Set (FOFormula 0) :=
  {φ | FoundationBridge.CalculusProvable T φ}

def Th₁ (T : SecondOrderProof.Theory) : Set (FOFormula 0) :=
  {φ | HenkinBridge.CalculusProvable T (.arith φ)}

/-- The first-order consequences of IΣ₁ with the generalized pigeonhole principle for Σ₂
formulas. -/
def G : Set (FOFormula 0) := Cn GPHPBaseTheory.{0}
/-- The first-order consequences of RCA₀ with the existence of a 2-random set relative to each
set. -/
noncomputable def H : Set (FOFormula 0) := Th₁ SecondOrderProof.RCA0RANTheory.{0}

theorem gamma_mem_difference : gammaSentence.{0} ∈ G \ H :=
  ⟨FoundationBridge.gamma_provable_from_gphp, randomness_does_not_prove_gamma⟩

theorem g_not_subset_h : ¬ G ⊆ H :=
  fun sub ↦ gamma_mem_difference.2 (sub gamma_mem_difference.1)

theorem separator_mem_h (φ : FOFormula 4) (hφ : φ.IsSigma 2) :
    SeparatorSyntax.sentence φ ∈ H :=
  HenkinBridge.randomness_proves_separator_sentence φ hφ

theorem universal_separator_mem_h : SeparatorSyntax.sentence universalSeparatorFormula.{0} ∈ H :=
  separator_mem_h _ universalSeparatorFormula_sigma2

theorem fixed_wphp_not_mem_h :
    WPHPSentences.sentence.{0} universalGraphFormula.{0} ∉ H := by
  obtain ⟨K,arith,h⟩ := exists_randomness_model_without_generalizedPigeonhole
  let _ : ExpArith K := arith
  obtain ⟨_,hI,c,S,_,rca,ran,_,injections,_⟩ := h
  have hI0 : ModelsISigma 0 K ∅ := (modelsFirstOrderISigma_iff 0 K).mp hI.zero
  obtain ⟨p₁, oneInj⟩ := injections 1
  obtain ⟨a,ha,_⟩ := oneInj.1 0 zero_lt_one
  obtain ⟨p,inj⟩ := injections (2*c)
  apply HenkinBridge.not_calculusProvable_of_countermodel
    ((SecondOrderProof.modelsRCA0RANTheory_iff S).mpr ⟨rca,ran⟩)
  intro hw
  exact (WPHPSentences.holds_sentence hI0 universalGraphFormula).mp hw ![p] c
    (lt_of_le_of_lt (zero_le : (0 : K) ≤ a) ha) inj

theorem fixed_wphp_mem_difference :
    WPHPSentences.sentence.{0} universalGraphFormula.{0} ∈ WPHPTheory.{0} 2 \ H :=
  ⟨⟨1, _, universalGraphFormula_sigma2, rfl⟩, fixed_wphp_not_mem_h⟩

theorem rca0_ran_does_not_prove_wphp : ¬ WPHPTheory.{0} 2 ⊆ H :=
  fun sub ↦ fixed_wphp_not_mem_h (sub fixed_wphp_mem_difference.1)

theorem separator_mem_difference_of_countermodel {M : Type} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (hG : ModelsGPHP 2 M)
    (φ : FOFormula 4) (hφ : φ.IsSigma 2) (fails : ¬ Sep φ M) :
    SeparatorSyntax.sentence φ ∈ H \ G :=
  ⟨separator_mem_h φ hφ, fun hp ↦ fails ((SeparatorSyntax.sentence_iff φ).mp
    (FoundationBridge.calculusProvable_sound hp (modelsGPHPBaseTheory_iff.mpr ⟨hI,hG⟩)))⟩

theorem universal_separator_mem_difference_of_countermodel {M : Type} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (hG : ModelsGPHP 2 M)
    (φ : FOFormula 4) (hφ : φ.IsSigma 2) (fails : ¬ Sep φ M) :
    SeparatorSyntax.sentence universalSeparatorFormula.{0} ∈ H \ G :=
  separator_mem_difference_of_countermodel hI hG _ universalSeparatorFormula_sigma2
    (fun hs ↦ fails (universalSeparator_implies_separator hI φ hφ hs))

theorem generalizedPigeonhole_randomness_incomparable_of_countermodel {M : Type} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (hG : ModelsGPHP 2 M)
    (φ : FOFormula 4) (hφ : φ.IsSigma 2) (fails : ¬ Sep φ M) :
    gammaSentence.{0} ∈ G \ H ∧ SeparatorSyntax.sentence φ ∈ H \ G ∧
      (¬ G ⊆ H) ∧ (¬ H ⊆ G) := by
  have sep := separator_mem_difference_of_countermodel hI hG φ hφ fails
  exact ⟨gamma_mem_difference,sep,g_not_subset_h,fun sub ↦ sep.2 (sub sep.1)⟩

theorem generalizedPigeonhole_randomness_incomparable_of_universal_sequence (occ : FOFormula 1) (hocc : occ.IsSigma 2)
    (extension : SeparatorDiagonal.UniversalSequenceProperty.{0} occ) :
    gammaSentence.{0} ∈ G \ H ∧
      SeparatorSyntax.sentence (SeparatorDiagonal.formula.{0} occ hocc) ∈ H \ G ∧
      (¬ G ⊆ H) ∧ (¬ H ⊆ G) := by
  obtain ⟨M,arith,h⟩ := SeparatorDiagonal.countermodel_of_universal_sequence occ hocc extension
  let _ : ExpArith M := arith
  exact generalizedPigeonhole_randomness_incomparable_of_countermodel h.2.1 h.2.2.1 _ (SeparatorDiagonal.formula_sigma ..) h.2.2.2

end Pigeonhole_Principle.FirstOrderComparison
