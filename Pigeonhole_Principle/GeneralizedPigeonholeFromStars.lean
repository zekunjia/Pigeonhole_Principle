module

public import Pigeonhole_Principle.StarCounterexampleSupport
public import Pigeonhole_Principle.ComparisonPresentationResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

theorem modelsGPHP_of_restrictedStar (hI : ModelsFirstOrderISigma (n + 1) M)
    (hI0 : ModelsISigma 0 M ∅) (hS : ModelsRestrictedStar (n + 1) M hI0) :
    ModelsGPHP (n + 2) M := by
  classical
  by_contra hnot
  obtain ⟨p, θ, hθ, m, hm, hinjections⟩ := exists_uniform_injections_of_not_gphp hnot
  obtain ⟨b, hb, hexp⟩ := exists_positive_exp_predecessor hm
  let ρ : FOFormula (p + 4) := UniformAllSubset.formula.{u} θ hθ
  have hρ : ρ.IsPi (n + 1) := UniformAllSubset.formula_isPi θ hθ
  let χ : FOFormula ((p + 3) + 4) := ComparisonPresentation.formula.{u} ρ hρ
  have hχ : χ.IsPi (n + 1) := ComparisonPresentation.formula_isPi ρ hρ
  have ha : (2 : M) ≤ 2 * b + 1 := by
    exact le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (zero_le : (0 : M) ≤ 2))
      le_self_add
  obtain ⟨N, hN⟩ := hS χ hχ (2 * b + 1) ha
  let s := N + 2
  have hs : (2 : M) ≤ s := le_add_self
  have hNs : N ≤ s := le_self_add
  obtain ⟨v, hinj⟩ := hinjections (exp2 s)
  let P := UniformAllSubset.partition θ hθ hI0 v s m hs
  have hT : P.Total := UniformAllSubset.total θ hθ hI0 v s m hs hinj
  have hhalf : P.system.HalfConcentrated :=
    UniformAllSubset.halfConcentrated θ hθ hI hI0 v s m hs hinj
  have hconc : P.system.Concentrated := hhalf.concentrated hI0
  have hwidth : P.WidthAtMost (b + 1) := by
    rw [← hexp]
    exact UniformAllSubset.width_atMost θ hθ hI hI0 v s m hs hinj
  obtain ⟨A, hA, hcardA, hfull⟩ := exists_full_mask hI0 s
  let C := P.comparisonPresentation A hA
  have hC : C.Presents := P.comparisonPresentation_presents hI hT A hA
  have hno : C.NoHomogeneous (2 * b + 1) :=
    P.comparisonPresentation_noHomogeneous hI hconc hb hwidth A hA
  have hrest : C.RestrictedStarHypotheses hI0 (2 * b + 1) :=
    P.comparisonPresentation_restricted hI hconc hb hwidth A hA hfull hI0
  have hformula : C = PresentedColoring.ofFormula χ hχ
      (Fin.snoc (Fin.snoc (Fin.snoc v m) s) s) s A hA := rfl
  have hstar : C.StarConclusion N := by
    rw [hformula]
    apply hN (Fin.snoc (Fin.snoc (Fin.snoc v m) s) s) s A hA
    · exact hC
    · exact hno
    · exact hrest
  obtain ⟨O, hO⟩ := exists_natural_orientation hI0 s A
  obtain ⟨x, hx, _hAx, hpersist⟩ := hstar A hA (fun _ _ H ↦ H) O hO (hcardA.symm ▸ hNs)
  apply P.comparisonPresentation_noPersistentStar hI hT A hA ?_ A O x hx hpersist
  intro y hy
  exact UniformAllSubset.star_resolved θ hθ hI0 v s m hs hinj hy

end Pigeonhole_Principle
