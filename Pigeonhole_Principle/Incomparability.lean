module

public import Pigeonhole_Principle.OrdinaryComparison
public import Pigeonhole_Principle.SeparatorCountermodel

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderComparison

open Randomness

/-- IΣ₁ with generalized pigeonhole for Σ₂ formulas and the first-order consequences of RCA₀
with relative 2-randomness are incomparable. Each theory proves an arithmetic sentence
that the other fails to prove. -/
theorem generalizedPigeonhole_randomness_incomparable :
    gammaSentence.{0} ∈ G \ H ∧ SeparatorSyntax.sentence universalSeparatorFormula.{0} ∈ H \ G ∧
      (¬ G ⊆ H) ∧ (¬ H ⊆ G) := by
  obtain ⟨M,arith,h⟩ := SeparatorDiagonal.exists_generalizedPigeonhole_model_without_universal_separator
  let _ : ExpArith M := arith
  exact generalizedPigeonhole_randomness_incomparable_of_countermodel h.2.1 h.2.2.1 _ universalSeparatorFormula_sigma2 h.2.2.2

namespace Ordinary

/-- IΣ₁ with generalized pigeonhole for Σ₂ formulas and the first-order consequences of RCA₀
with relative 2-randomness are incomparable. Each theory proves an arithmetic sentence
that the other fails to prove. -/
theorem generalizedPigeonhole_randomness_incomparable :
    translate gammaSentence.{0} ∈ G \ H ∧
    translate (SeparatorSyntax.sentence universalSeparatorFormula.{0}) ∈ H \ G ∧
      (¬ G ⊆ H) ∧ (¬ H ⊆ G) := by
  have h := FirstOrderComparison.generalizedPigeonhole_randomness_incomparable.2.1
  have sep : translate (SeparatorSyntax.sentence universalSeparatorFormula.{0}) ∈ H \ G :=
    ⟨(translate_mem_h _).mpr h.1, fun hp ↦ h.2 ((translate_mem_g _).mp hp)⟩
  exact ⟨gamma_mem_difference,sep,g_not_subset_h,fun sub ↦ sep.2 (sub sep.1)⟩

end Ordinary
end Pigeonhole_Principle.FirstOrderComparison
