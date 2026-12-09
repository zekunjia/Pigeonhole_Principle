module

public import Pigeonhole_Principle.WitnessSystems
public import Pigeonhole_Principle.PairColor

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

namespace WitnessSystem

def restrict (S : WitnessSystem n M) (D : M) (hD : D < exp2 S.bound) :
    WitnessSystem n M :=
  { S with code := D, code_lt := hD }

theorem restrict_rel (S : WitnessSystem n M) (D : M) (hD : D < exp2 S.bound)
    (x z : M) : (S.restrict D hD).Rel x z ↔ S.Rel x z := Iff.rfl

theorem restrict_total (S : WitnessSystem n M) (hS : S.Total)
    (D : M) (hD : D < exp2 S.bound) (hsub : MaskSubset S.bound D S.code) :
    (S.restrict D hD).Total := by
  intro x hx
  exact hS x ⟨hx.1, hsub x hx.1 hx.2⟩

theorem remaining_subset (S : WitnessSystem n M) {W E : M}
    (hE : S.IsRemaining W E) : MaskSubset S.bound E S.code :=
  fun x hx hbit ↦ ((hE.2 x hx).mp hbit).1

theorem remaining_restrict (S : WitnessSystem n M) {W E V F : M}
    (hE : S.IsRemaining W E)
    (hF : (S.restrict E hE.1).IsRemaining V F) :
    S.IsRemaining (max W V) F := by
  refine ⟨hF.1, fun x hx ↦ ?_⟩
  rw [hF.2 x hx]
  change (bitM E x = 1 ∧ ¬ ∃ z < V, S.Rel x z) ↔ _
  rw [hE.2 x hx]
  constructor
  · rintro ⟨⟨hbit, hW⟩, hV⟩
    refine ⟨hbit, ?_⟩
    rintro ⟨z, hz, hr⟩
    rcases lt_max_iff.mp hz with hzW | hzV
    · exact hW ⟨z, hzW, hr⟩
    · exact hV ⟨z, hzV, hr⟩
  · rintro ⟨hbit, hmax⟩
    exact ⟨⟨hbit, fun ⟨z, hz, hr⟩ ↦
      hmax ⟨z, lt_of_lt_of_le hz (le_max_left _ _), hr⟩⟩,
      fun ⟨z, hz, hr⟩ ↦ hmax ⟨z, lt_of_lt_of_le hz (le_max_right _ _), hr⟩⟩

end WitnessSystem

theorem AllTotalUnitHalf.power_concentration (hhalf : AllTotalUnitHalf n M)
    (S : WitnessSystem n M) (hS : S.Total)
    (hpos : 0 < cardMask S.bound S.code) (t : ℕ) :
    ∃ W E : M, S.IsRemaining W E ∧
      (2 : M) ^ (t + 1) * cardMask S.bound E < cardMask S.bound S.code := by
  induction t with
  | zero =>
      simpa only [WitnessSystem.UnitHalf, Nat.zero_add, pow_one] using hhalf S hS hpos
  | succ t ih =>
      obtain ⟨W, E, hE, hsmall⟩ := ih
      by_cases hz : cardMask S.bound E = 0
      · exact ⟨W, E, hE, by rw [hz, mul_zero]; exact hpos⟩
      · have hEpos : 0 < cardMask S.bound E := lt_of_le_of_ne zero_le (Ne.symm hz)
        obtain ⟨V, F, hF, hless⟩ := hhalf (S.restrict E hE.1)
          (S.restrict_total hS E hE.1 (S.remaining_subset hE)) hEpos
        refine ⟨max W V, F, S.remaining_restrict hE hF, ?_⟩
        have hmul := mul_lt_mul_of_pos_left hless (pow_pos ExpArith.two_pos (t + 1))
        change (2 : M) ^ (t + 1) * (2 * cardMask S.bound F) <
          (2 : M) ^ (t + 1) * cardMask S.bound E at hmul
        simpa only [Nat.succ_eq_add_one, pow_succ, mul_assoc] using lt_trans hmul hsmall

theorem AllTotalUnitHalf.unit_concentration (hhalf : AllTotalUnitHalf n M)
    (S : WitnessSystem n M) (hS : S.Total)
    (hpos : 0 < cardMask S.bound S.code) (k : ℕ) :
    ∃ W E : M, S.IsRemaining W E ∧
      (k : M) * cardMask S.bound E < cardMask S.bound S.code := by
  obtain ⟨W, E, hE, hsmall⟩ := hhalf.power_concentration S hS hpos k
  have hk : k ≤ 2 ^ (k + 1) := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
  have hkM : (k : M) ≤ (2 : M) ^ (k + 1) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ExpArith.natCast_strictMono.monotone hk
  exact ⟨W, E, hE, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkM zero_le) hsmall⟩

end Pigeonhole_Principle
