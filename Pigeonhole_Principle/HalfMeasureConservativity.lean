module

public import Pigeonhole_Principle.PathPreservation
public import Pigeonhole_Principle.HalfMeasureConsequences

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

variable {M : Type*} [ExpArith M]

theorem halfWWKL_expansion [Countable M] (hI : ModelsFirstOrderISigma 1 M) (hw : ModelsWPHP 2 M) :
    ∃ S : Set (Set M), S.Countable ∧ ModelsRCA0 M S ∧ ModelsHalfWWKL M S :=
  halfWWKL_expansion_of_step hI hw halfPathStep

end Pigeonhole_Principle.HalfMeasureTrees

namespace Pigeonhole_Principle.FirstOrderComparison

theorem halfWWKL_subset_w : halfWWKLConsequences ⊆ W := by
  intro φ derivation
  apply FoundationBridge.calculusProvable_of_semantic (fun _ h ↦ Or.inl (Or.inl h))
  intro M _ hm
  obtain ⟨N,ar,e,he,count,_⟩ := exists_countable_elementary_submodel (0:M)
  let _ : ExpArith N := ar
  let _ : Countable N := count
  obtain ⟨hi,hw⟩ := (models_W_iff (M := N)).mp (fun ψ hψ ↦ (he.sentence_iff ψ).mpr (hm _ hψ))
  obtain ⟨S,_,rca,wwkl⟩ := HalfMeasureTrees.halfWWKL_expansion hi hw
  exact (he.sentence_iff φ).mp (HenkinBridge.calculusProvable_sound derivation
    ((HalfMeasureTrees.HalfSyntax.models_theory S).mpr ⟨rca,wwkl⟩))

/-- The first-order consequences of 2-WWKL₀(1/2) are exactly those of IΣ₁ with weak pigeonhole
for Σ₂ formulas. -/
theorem halfWWKL_first_order : halfWWKLConsequences = W :=
  Set.Subset.antisymm halfWWKL_subset_w w_subset_halfWWKL

/-- The generalized pigeonhole theory and the first-order theory of relative 2-randomness are
incomparable. Both lie strictly between the Σ₂ cardinality and weak pigeonhole theories
over IΣ₁. -/
theorem strict_theory_bounds_and_halfWWKL_consequences :
    (C ⊂ H ∧ H ⊂ W) ∧ (C ⊂ G ∧ G ⊂ W) ∧
    (¬ H ⊆ G) ∧ (¬ G ⊆ H) ∧ (¬ FirstOrderProof.WPHPTheory.{0} 2 ⊆ H) ∧
    H ⊂ halfWWKLConsequences ∧ halfWWKLConsequences = W :=
  ⟨strict_brackets.1,strict_brackets.2,generalizedPigeonhole_randomness_incomparable.2.2.2,g_not_subset_h,
    rca0_ran_does_not_prove_wphp,h_strictly_below_halfWWKL,halfWWKL_first_order⟩

end Pigeonhole_Principle.FirstOrderComparison
