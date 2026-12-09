module

public import Pigeonhole_Principle.RankedInjection
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem modelsWPHP_implies_allTotalUnitHalf {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hWPHP : ModelsWPHP (n + 1) M) :
    AllTotalUnitHalf n M := by
  intro S hTotal hpos
  by_contra hnot
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let h := divM (cardMask S.bound S.code) 2
  have hTotal' : ∀ x < S.bound, bitM S.code x = 1 → ∃ z, S.Rel x z :=
    fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩
  have hStages : ∀ W : M, ∃ D : M,
      (∀ x < S.bound, bitM D x = 1 ↔ bitM S.code x = 1 ∧ ∃ z < W, S.Rel x z) ∧
        cardMask S.bound D ≤ h := by
    intro W
    obtain ⟨D, hD⟩ := S.stage_exists hI W
    obtain ⟨E, hE⟩ := S.remaining_exists hI W
    exact ⟨D, hD.2, S.stage_bound_of_not_unitHalf hI0 hnot hD hE⟩
  have hh : 0 < h := stage_bound_pos_of_nonempty hI S.pi_relation hTotal' hStages hpos
  obtain ⟨p, θ, hθ, v, hInjection⟩ := exists_ranked_formulaInjection hI S.pi_relation
    S.bound S.code (2 * h) h hTotal' (two_mul_divM_two_le hI0 _) hStages
  exact hWPHP θ hθ v h hh hInjection

end Pigeonhole_Principle
