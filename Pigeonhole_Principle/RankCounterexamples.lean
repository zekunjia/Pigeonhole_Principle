module

public import Pigeonhole_Principle.RankedInjection
public import Pigeonhole_Principle.WitnessStages
public import Pigeonhole_Principle.WeightedConcentration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem exists_formulaInjection_of_not_unitHalf (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) (hTotal : S.Total)
    (hpos : 0 < cardMask S.bound S.code) (hnot : ¬ S.UnitHalf) :
    let h := divM (cardMask S.bound S.code) 2
    0 < h ∧ ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma (n + 1) ∧
      ∃ v : Fin p → M, FormulaInjection θ v (2 * h) h := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let h := divM (cardMask S.bound S.code) 2
  have htotal : ∀ x < S.bound, bitM S.code x = 1 → ∃ z, S.Rel x z :=
    fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩
  have hstages : ∀ W : M, ∃ D : M,
      (∀ x < S.bound, bitM D x = 1 ↔ bitM S.code x = 1 ∧ ∃ z < W, S.Rel x z) ∧
        cardMask S.bound D ≤ h := by
    intro W
    obtain ⟨D, hD⟩ := S.stage_exists hI W
    obtain ⟨E, hE⟩ := S.remaining_exists hI W
    exact ⟨D, hD.2, S.stage_bound_of_not_unitHalf hI0 hnot hD hE⟩
  exact ⟨stage_bound_pos_of_nonempty hI S.pi_relation htotal hstages hpos,
    exists_ranked_formulaInjection hI S.pi_relation S.bound S.code (2 * h) h
      htotal (two_mul_divM_two_le hI0 _) hstages⟩

theorem exists_formulaInjection_of_weight_failure (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) (hTotal : S.Total)
    (μ : CodedWeight S.bound S.code) (hpos : 0 < μ.norm)
    (hfail : ∀ W E : M, S.IsWeightedRemaining μ W E →
      μ.norm ≤ 2 * cardMask μ.copyBound E) :
    let h := divM μ.norm 2
    0 < h ∧ ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma (n + 1) ∧
      ∃ v : Fin p → M, FormulaInjection θ v (2 * h) h := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨T, hB, hA, hrel, hT⟩ := S.exists_pullback hTotal μ.copyBound μ.copies
    μ.copies_lt mUnpair1 (Delta0Function.unpair1 hI0)
    (fun p hp hbit ↦ μ.mem_owner hp hbit)
  have hcard : cardMask T.bound T.code = μ.norm := by
    simp only [hB, hA, CodedWeight.norm]
  have hnot : ¬ T.UnitHalf := by
    rintro ⟨W, E, hE, hsmall⟩
    have hweighted : S.IsWeightedRemaining μ W E := by
      refine ⟨?_, fun p hp ↦ ?_⟩
      · simpa only [hB] using hE.1
      · have hpT : p < T.bound := hB.symm ▸ hp
        simpa only [hA, hrel] using hE.2 p hpT
    have hlarge := hfail W E hweighted
    rw [hcard, hB] at hsmall
    exact not_lt_of_ge hlarge hsmall
  simpa only [hcard] using exists_formulaInjection_of_not_unitHalf hI T hT
    (hcard.symm ▸ hpos) hnot

end Pigeonhole_Principle
