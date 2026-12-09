module

public import Pigeonhole_Principle.WeightedConcentration
public import Pigeonhole_Principle.UnitWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

namespace WitnessSystem

theorem unit_weight_remaining (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight S.bound S.code)
    (hu : ∀ x < S.bound, μ.value x = 1) {W E : M}
    (hE : S.IsWeightedRemaining μ W E) :
    ∃ H : M, S.IsRemaining W H ∧ cardMask μ.copyBound E = cardMask S.bound H := by
  have hlookup : Delta0Definable (fun v : Fin 1 → M ↦
      bitM E (mPair (v 0) 0) = 1) :=
    (Delta0Function.bit hI0 (.const E)
      (Delta0Function.pair hI0 (.var 0) (.const 0))).eq (.const 1)
  obtain ⟨H, hH, hHs⟩ := hlookup.exists_bitmask hI0 S.bound
  simp only [Matrix.cons_val_zero] at hHs
  have hrem : S.IsRemaining W H := by
    refine ⟨hH, fun x hx ↦ ?_⟩
    rw [hHs x hx]
    have hp : mPair x 0 < μ.copyBound :=
      mPair_lt_weightCopyBound hI0 hx (exp2_pos μ.width)
    constructor
    · intro hbit
      obtain ⟨hcopy, hnot⟩ := (hE.2 _ hp).mp hbit
      have hmem := ((weightCopy_pair_iff hI0 S.bound S.code μ.width μ.row x 0).mp
        ((μ.copies_spec _ hp).mp hcopy)).2.1
      refine ⟨hmem, ?_⟩
      simpa only [mUnpair1_mPair hI0] using hnot
    · rintro ⟨hmem, hnot⟩
      have hz : 0 < μ.value x := by rw [hu x hx]; exact zero_lt_one
      apply (hE.2 _ hp).mpr
      refine ⟨(μ.pair_mem hI0 hx hmem hz).2, ?_⟩
      simpa only [mUnpair1_mPair hI0] using hnot
  have hspec : ∀ p < μ.copyBound, bitM E p = 1 ↔
      WeightCopy S.bound H μ.width μ.row p := by
    intro p hp
    rw [hE.2 p hp]
    constructor
    · rintro ⟨hcopy, hnot⟩
      obtain ⟨hx, hmem, hj⟩ := (μ.copies_spec p hp).mp hcopy
      exact ⟨hx, (hrem.2 _ hx).mpr ⟨hmem, hnot⟩, hj⟩
    · rintro ⟨hx, hmem, hj⟩
      obtain ⟨hmem', hnot⟩ := (hrem.2 _ hx).mp hmem
      exact ⟨(μ.copies_spec p hp).mpr ⟨hx, hmem', hj⟩, hnot⟩
  let ν : CodedWeight S.bound H :=
    ⟨μ.width, μ.row, μ.row_lt, E, hE.1, hspec⟩
  exact ⟨H, hrem, ν.norm_eq_card_of_unit hI0 hu⟩

end WitnessSystem

theorem AllTotalConcentrated.allTotalUnitHalf
    (hconc : AllTotalConcentrated n M) (hI0 : ModelsISigma 0 M ∅) :
    AllTotalUnitHalf n M := by
  intro S hS hpos
  obtain ⟨μ, hu, hnorm⟩ := CodedWeight.exists_unit hI0 S.bound S.code
  have hμpos : 0 < μ.norm := hnorm.symm ▸ hpos
  obtain ⟨W, E, hE, hsmall⟩ := hconc S hS μ hμpos 2 (by decide)
  obtain ⟨H, hH, hcard⟩ := S.unit_weight_remaining hI0 μ hu hE
  refine ⟨W, H, hH, ?_⟩
  simpa only [Nat.cast_ofNat, hcard, hnorm] using hsmall

theorem allTotalConcentrated_iff_allTotalUnitHalf (hI0 : ModelsISigma 0 M ∅) :
    AllTotalConcentrated n M ↔ AllTotalUnitHalf n M :=
  ⟨fun h ↦ h.allTotalUnitHalf hI0, fun h ↦ h.allTotalConcentrated hI0⟩

end Pigeonhole_Principle
