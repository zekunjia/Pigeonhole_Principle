module

public import Pigeonhole_Principle.HalfMeasureConservativity
public import Pigeonhole_Principle.OrdinaryTheoryBounds

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderComparison.Ordinary

open OrdinaryRelative SecondOrderProof

noncomputable def halfTheory : SecondOrderProof.Theory :=
  OrdinaryRCA0Theory ∪ ordinarySecondOrder.{0} '' HalfMeasureTrees.HalfSyntax.scheme.{0}

noncomputable def halfConsequences : Set Sentence := consequences halfTheory

private theorem ordinary_axioms {φ : SecondOrderProof.Formula 0 0} (h : φ ∈ halfTheory) :
    SecondOrderIsOrdinary φ := by
  rcases h with h|⟨ψ,_,rfl⟩
  · exact ordinaryRCA0Theory_isOrdinary h
  · exact ordinarySecondOrder_isOrdinary ψ

private theorem half_models {M : Type} [ExpArith M] (hi : ModelsFirstOrderISigma 1 M) (S : Set (Set M)) :
    ModelsTheory halfTheory M S ↔ ModelsTheory HalfMeasureTrees.HalfSyntax.theory.{0} M S := by
  constructor
  · intro h
    have rca := (modelsOrdinaryRCA0Theory_iff_rca0 hi S).mp (fun θ hθ ↦ h θ (Or.inl hθ))
    rintro θ (hθ|hθ)
    · exact (modelsRCA0Theory_iff S).mpr rca θ hθ
    · exact (holds_ordinarySecondOrder hi θ Fin.elim0 Fin.elim0 S).mp (h _ (Or.inr ⟨θ,hθ,rfl⟩))
  · intro h
    have rca := (modelsRCA0Theory_iff S).mp (fun θ hθ ↦ h θ (Or.inl hθ))
    rintro θ (hθ|⟨ψ,hψ,rfl⟩)
    · exact (modelsOrdinaryRCA0Theory_iff_rca0 hi S).mpr rca θ hθ
    · exact (holds_ordinarySecondOrder hi ψ Fin.elim0 Fin.elim0 S).mpr (h _ (Or.inr hψ))

theorem mem_half (φ : Sentence) : φ ∈ halfConsequences ↔ φ.val ∈ halfWWKLConsequences := by
  constructor
  · intro h
    apply HenkinBridge.calculusProvable_of_semantic (fun _ ax ↦ Or.inl (arithmeticTheory_subset_rca0 ax))
    intro M _ S hm
    obtain ⟨rca,_⟩ := (HalfMeasureTrees.HalfSyntax.models_theory S).mp hm
    have hi : ModelsFirstOrderISigma 1 M := ModelsOracleISigma.firstOrder
      (oracleISigma_of_rca0 rca (ModelsDelta1CA.empty_mem rca.1.2))
    exact OrdinaryHenkinBridge.calculusProvable_sound h (fun _ ax ↦ ordinary_axioms ax)
      (show SecondOrderIsOrdinary (.arith φ.val) from φ.property) ((half_models hi S).mpr hm)
  · intro h
    apply OrdinaryHenkinBridge.calculusProvable_of_semantic (fun _ ax ↦ Or.inl (ordinaryBaseTheory_subset ax))
      (fun _ ax ↦ ordinary_axioms ax) (show SecondOrderIsOrdinary (.arith φ.val) from φ.property)
    intro M _ S hi hm
    exact HenkinBridge.calculusProvable_sound h ((half_models hi S).mp hm)

/-- The first-order consequences of 2-WWKL₀(1/2) are exactly those of IΣ₁ with weak pigeonhole
for Σ₂ formulas. -/
theorem halfWWKL_first_order : halfConsequences = W := by
  ext φ
  rw [mem_half,FirstOrderComparison.halfWWKL_first_order,mem_w]

/-- The generalized pigeonhole theory and the first-order theory of relative 2-randomness are
incomparable. Both lie strictly between the Σ₂ cardinality and weak pigeonhole theories
over IΣ₁. -/
theorem strict_theory_bounds_and_halfWWKL_consequences :
    (C ⊂ H ∧ H ⊂ W) ∧ (C ⊂ G ∧ G ⊂ W) ∧ (¬ H ⊆ G) ∧ (¬ G ⊆ H) ∧
    (∃ φ : Sentence, φ ∈ W ∧ φ ∉ H) ∧ H ⊂ halfConsequences ∧ halfConsequences = W := by
  obtain ⟨a,b,c,d⟩ := strict_theory_bounds_and_incomparability
  have fixed := FirstOrderComparison.fixed_wphp_mem_difference
  let θ := FirstOrderProof.WPHPSentences.sentence.{0} Randomness.universalGraphFormula.{0}
  have prov : FoundationBridge.CalculusProvable WBase θ :=
    FoundationBridge.calculusProvable_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
      (fun _ _ hm ↦ hm θ (Or.inr fixed.1))
  have ord : translate θ ∈ W :=
    (OrdinaryHenkinBridge.calculusProvable_firstOrder_iff (T := WBase) (fun _ h ↦ Or.inl h) θ).mpr prov
  exact ⟨a,b,c,d,⟨translate θ,ord,fixed_wphp_not_mem_h⟩,halfWWKL_first_order.symm ▸ a.2,halfWWKL_first_order⟩

end Pigeonhole_Principle.FirstOrderComparison.Ordinary
