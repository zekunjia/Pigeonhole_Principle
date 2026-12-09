module

public import Pigeonhole_Principle.HalfConcentration
public import Pigeonhole_Principle.RestrictedWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M] {S : WitnessSystem n M}

theorem HalfConcentrated.power_concentration (hhalf : S.HalfConcentrated)
    (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight S.bound S.code)
    (hpos : 0 < μ.norm) (t : ℕ) :
    ∃ W E : M, S.IsWeightedRemaining μ W E ∧
      (2 : M) ^ (t + 1) * cardMask μ.copyBound E < μ.norm := by
  induction t with
  | zero =>
      simpa only [Nat.zero_add, pow_one] using hhalf μ hpos
  | succ t ih =>
      obtain ⟨W, E, hE, hsmall⟩ := ih
      by_cases hz : cardMask μ.copyBound E = 0
      · exact ⟨W, E, hE, by rw [hz, mul_zero]; exact hpos⟩
      · have hEpos : 0 < cardMask μ.copyBound E :=
          lt_of_le_of_ne zero_le (Ne.symm hz)
        obtain ⟨ν, hbound, hcopies, hnorm⟩ := S.exists_remaining_weight hI0 μ hE
        have hνpos : 0 < ν.norm := by simpa only [hnorm] using hEpos
        obtain ⟨V, F, hF, hless⟩ := hhalf ν hνpos
        have hless' : 2 * cardMask μ.copyBound F < cardMask μ.copyBound E := by
          simpa only [hbound, hnorm] using hless
        refine ⟨max W V, F, S.weightedRemaining_compose hE hbound hcopies hF, ?_⟩
        have hmul := mul_lt_mul_of_pos_left hless' (pow_pos ExpArith.two_pos (t + 1))
        simpa only [Nat.succ_eq_add_one, pow_succ, mul_assoc] using lt_trans hmul hsmall

theorem HalfConcentrated.standard_concentration (hhalf : S.HalfConcentrated)
    (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight S.bound S.code)
    (hpos : 0 < μ.norm) (k : ℕ) :
    ∃ W E : M, S.IsWeightedRemaining μ W E ∧
      (k : M) * cardMask μ.copyBound E < μ.norm := by
  obtain ⟨W, E, hE, hsmall⟩ := hhalf.power_concentration hI0 μ hpos k
  have hk : k ≤ 2 ^ (k + 1) := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
  have hkM : (k : M) ≤ (2 : M) ^ (k + 1) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ExpArith.natCast_strictMono.monotone hk
  exact ⟨W, E, hE, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkM zero_le) hsmall⟩

theorem HalfConcentrated.concentrated (hhalf : S.HalfConcentrated)
    (hI0 : ModelsISigma 0 M ∅) : S.Concentrated := by
  intro μ hpos k _hk
  exact hhalf.standard_concentration hI0 μ hpos k

theorem halfConcentrated_iff_concentrated (hI0 : ModelsISigma 0 M ∅) :
    S.HalfConcentrated ↔ S.Concentrated :=
  ⟨fun h ↦ h.concentrated hI0, fun h ↦ h.halfConcentrated⟩

end WitnessSystem

end Pigeonhole_Principle
