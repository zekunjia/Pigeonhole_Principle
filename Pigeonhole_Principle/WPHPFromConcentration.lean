module

public import Pigeonhole_Principle.GraphSystems
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem allTotalUnitHalf_implies_modelsWPHP (hI : ModelsFirstOrderISigma n M)
    (hhalf : AllTotalUnitHalf n M) : ModelsWPHP (n + 1) M := by
  intro p θ hθ v h hh hinj
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨S, _hSB, hcard, htotal, hbound, hinjective⟩ :=
    exists_graphSystem_of_formulaInjection hI0 θ hθ v (2 * h) h hinj
  have hpos : 0 < cardMask S.bound S.code := by
    rw [hcard]
    exact mul_pos ExpArith.two_pos hh
  obtain ⟨W, E, hE, hsmall⟩ := hhalf S htotal hpos
  obtain ⟨D, hD⟩ := S.stage_exists hI W
  have hstage : cardMask S.bound D ≤ h :=
    stage_card_le_of_witness_injection hI S mUnpair1
      (Delta0Function.unpair1 hI0) h hbound hinjective hD
  have hpart := S.stage_remaining_card hI0 hD hE
  rw [hcard] at hsmall hpart
  have hrem : cardMask S.bound E < h := by
    by_contra hnot
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left (not_lt.mp hnot) zero_le) hsmall
  have hcontr : 2 * h < 2 * h := by
    calc
      2 * h = cardMask S.bound D + cardMask S.bound E := hpart.symm
      _ < h + h := add_lt_add_of_le_of_lt hstage hrem
      _ = 2 * h := (two_mul h).symm
  exact (lt_irrefl _ hcontr)

end Pigeonhole_Principle
