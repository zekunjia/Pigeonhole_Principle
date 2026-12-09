module

public import Pigeonhole_Principle.SourcePartitionSystems
public import Pigeonhole_Principle.IndividualConcentration

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

variable {M : Type*} [ExpArith M] {n : ℕ}

theorem copy_endpoints (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d : M)
    (μ : CodedWeight (system γ hγ hI0 s d).bound (system γ hγ hI0 s d).code)
    {p : M} (hp : p < μ.copyBound) (hcopy : bitM μ.copies p = 1) :
    mUnpair1 (mUnpair1 p) < mUnpair2 (mUnpair1 p) ∧
      mUnpair2 (mUnpair1 p) < s := by
  obtain ⟨u, v, huv, hv, hpair⟩ :=
    (system_mem_iff γ hγ hI0 s d (mUnpair1 p)).mp (μ.mem_owner hp hcopy)
  rw [← hpair, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact ⟨huv, hv⟩

theorem cut_witness (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d : M)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d)
    {j : M} (hj : j < exp2 s) :
    ∃ z : M, ∀ x : M, (system γ hγ hI0 s d).Mem x →
      bitM j (mUnpair1 x) ≠ bitM j (mUnpair2 x) →
        (system γ hγ hI0 s d).Rel x z := by
  obtain ⟨y, hy⟩ := hG.1 j
  have hyd : y < d := hG.2.1 j y hy
  obtain ⟨w, hw⟩ := hy
  refine ⟨mPair j (mPair y w), ?_⟩
  intro x hx hbits
  obtain ⟨u, v, huv, hv, rfl⟩ := (system_mem_iff γ hγ hI0 s d x).mp hx
  apply (system_rel_pair_iff γ hγ hI0 s d u v j y w).mpr
  exact ⟨huv, hv, hj, hyd, hw, by
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hbits⟩

theorem remaining_below_cut (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) (s d : M)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d)
    (μ : CodedWeight (system γ hγ hI0 s d).bound (system γ hγ hI0 s d).code)
    {j A : M} (hj : j < exp2 s)
    (hA : ∀ p < μ.copyBound, bitM A p = 1 ↔ bitM μ.copies p = 1 ∧
      bitM j (mUnpair1 (mUnpair1 p)) = bitM j (mUnpair2 (mUnpair1 p))) :
    ∃ W E : M, (system γ hγ hI0 s d).IsWeightedRemaining μ W E ∧
      cardMask μ.copyBound E ≤ cardMask μ.copyBound A := by
  let S := system γ hγ hI0 s d
  obtain ⟨z, hz⟩ := cut_witness γ hγ hI0 s d hG hj
  obtain ⟨H, hH⟩ := S.remaining_exists hI (z + 1)
  obtain ⟨E, hE⟩ := S.weightedRemaining_of_remaining hI0 μ hH
  refine ⟨z + 1, E, hE, cardMask_le_of_bits_le hI0 μ.copyBound E A ?_⟩
  intro p hp
  rcases bitM_eq_zero_or_one hI0 E p with hzero | hone
  · rw [hzero]
    exact zero_le
  · have hrest := (hE.2 p hp).mp hone
    have hagree : bitM j (mUnpair1 (mUnpair1 p)) =
        bitM j (mUnpair2 (mUnpair1 p)) := by
      by_contra hne
      exact hrest.2 ⟨z, ExpArith.lt_add_one z,
        hz (mUnpair1 p) (μ.mem_owner hp hrest.1) hne⟩
    rw [hone, (hA p hp).mpr ⟨hrest.1, hagree⟩]

end Pigeonhole_Principle.SourcePartition
