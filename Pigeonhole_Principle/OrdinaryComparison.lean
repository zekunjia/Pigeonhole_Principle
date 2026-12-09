module

public import Pigeonhole_Principle.TheoryComparison

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderComparison.Ordinary

open Randomness FirstOrderProof OrdinaryRelative

abbrev Sentence := {φ : FOFormula 0 // FormulaIsOrdinary φ}

noncomputable def translate (φ : FOFormula 0) : Sentence :=
  ⟨ordinaryEquivalent.{0} φ, ordinaryEquivalent_isOrdinary φ⟩

def consequences (T : SecondOrderProof.Theory) : Set Sentence :=
  {φ | OrdinaryHenkinBridge.CalculusProvable T (.arith φ.val)}

/-- The first-order consequences of IΣ₁ with the generalized pigeonhole principle for Σ₂
formulas. -/
noncomputable def G : Set Sentence := consequences OrdinaryHenkinBridge.GPHPBaseTheory
/-- The first-order consequences of RCA₀ with the existence of a 2-random set relative to each
set. -/
noncomputable def H : Set Sentence := consequences OrdinaryRCA0RANTheory.{0}

theorem translate_mem_g (φ : FOFormula 0) :
    translate φ ∈ G ↔ φ ∈ FirstOrderComparison.G :=
  OrdinaryHenkinBridge.calculusProvable_firstOrder_iff (fun _ hx ↦ Or.inl hx) φ

theorem translate_mem_h (φ : FOFormula 0) :
    translate φ ∈ H ↔ φ ∈ FirstOrderComparison.H :=
  OrdinaryHenkinBridge.calculusProvable_rca0RAN_iff (.arith φ)

theorem gamma_mem_difference : translate gammaSentence.{0} ∈ G \ H :=
  ⟨(translate_mem_g _).mpr FirstOrderComparison.gamma_mem_difference.1,
    fun h ↦ FirstOrderComparison.gamma_mem_difference.2 ((translate_mem_h _).mp h)⟩

theorem g_not_subset_h : ¬ G ⊆ H :=
  fun sub ↦ gamma_mem_difference.2 (sub gamma_mem_difference.1)

theorem fixed_wphp_not_mem_h :
    translate (WPHPSentences.sentence.{0} universalGraphFormula.{0}) ∉ H :=
  fun h ↦ FirstOrderComparison.fixed_wphp_not_mem_h ((translate_mem_h _).mp h)

/-- RCA₀ with relative 2-randomness fails to prove the weak pigeonhole scheme for Σ₂ formulas. -/
theorem rca0_ran_does_not_prove_wphp : ¬ translate '' WPHPTheory.{0} 2 ⊆ H :=
  fun sub ↦ fixed_wphp_not_mem_h (sub ⟨_,FirstOrderComparison.fixed_wphp_mem_difference.1,rfl⟩)

theorem universal_separator_mem_h :
    translate (SeparatorSyntax.sentence universalSeparatorFormula.{0}) ∈ H :=
  (translate_mem_h _).mpr FirstOrderComparison.universal_separator_mem_h

theorem separator_mem_difference_of_countermodel {M : Type} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (hG : ModelsGPHP 2 M)
    (φ : FOFormula 4) (hφ : φ.IsSigma 2) (fails : ¬ Sep φ M) :
    translate (SeparatorSyntax.sentence φ) ∈ H \ G := by
  have sep := FirstOrderComparison.separator_mem_difference_of_countermodel hI hG φ hφ fails
  exact ⟨(translate_mem_h _).mpr sep.1,fun h ↦ sep.2 ((translate_mem_g _).mp h)⟩

theorem generalizedPigeonhole_randomness_incomparable_of_universal_sequence (occ : FOFormula 1) (hocc : occ.IsSigma 2)
    (extension : SeparatorDiagonal.UniversalSequenceProperty.{0} occ) :
    translate gammaSentence.{0} ∈ G \ H ∧
      translate (SeparatorSyntax.sentence (SeparatorDiagonal.formula.{0} occ hocc)) ∈ H \ G ∧
      (¬ G ⊆ H) ∧ (¬ H ⊆ G) := by
  have sv := (FirstOrderComparison.generalizedPigeonhole_randomness_incomparable_of_universal_sequence occ hocc extension).2.1
  have ss : translate (SeparatorSyntax.sentence (SeparatorDiagonal.formula.{0} occ hocc)) ∈ H \ G :=
    ⟨(translate_mem_h _).mpr sv.1,fun h ↦ sv.2 ((translate_mem_g _).mp h)⟩
  exact ⟨gamma_mem_difference,ss,g_not_subset_h,fun sub ↦ ss.2 (sub ss.1)⟩

end Pigeonhole_Principle.FirstOrderComparison.Ordinary
