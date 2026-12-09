module

public import Pigeonhole_Principle.AllSubsetPartitionSystems
public import Pigeonhole_Principle.BinaryCutAveraging
public import Pigeonhole_Principle.IndividualConcentration

@[expose] public section

namespace Pigeonhole_Principle.AllSubsetPartition

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem halfConcentrated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) (s : M)
    (hdom : ∀ j, S.Mem j ↔ j < exp2 s) (hT : S.Total) :
    (system S hI0 s).HalfConcentrated := by
  intro μ hpos
  let u : M → M := fun p ↦ mUnpair1 (mUnpair1 p)
  let v : M → M := fun p ↦ mUnpair2 (mUnpair1 p)
  have hu : Delta0Function (fun q : Fin 1 → M ↦ u (q 0)) :=
    .unpairLeft hI0 (.unpairLeft hI0 (.var 0))
  have hv : Delta0Function (fun q : Fin 1 → M ↦ v (q 0)) :=
    .unpairRight hI0 (.unpairLeft hI0 (.var 0))
  have hends : ∀ p < μ.copyBound, bitM μ.copies p = 1 →
      u p < s ∧ v p < s ∧ u p ≠ v p := by
    intro p hp hcopy
    obtain ⟨a, b, hab, hb, hpair⟩ := (system_mem_iff S hI0 s _).mp (μ.mem_owner hp hcopy)
    dsimp [u, v]
    rw [← hpair, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨lt_trans hab hb, hb, ne_of_lt hab⟩
  obtain ⟨j, hj, A, _hAbound, hA, hsmall⟩ :=
    BinaryCut.exists_strict_cut hI0 s μ.copyBound μ.copies u v hu hv hends hpos
  obtain ⟨z, hz⟩ := cut_witness S hI0 s hdom hT hj
  obtain ⟨H, hH⟩ := (system S hI0 s).remaining_exists hI (z + 1)
  obtain ⟨E, hE⟩ := (system S hI0 s).weightedRemaining_of_remaining hI0 μ hH
  have hle : cardMask μ.copyBound E ≤ cardMask μ.copyBound A := by
    apply cardMask_le_of_bits_le hI0
    intro p hp
    rcases bitM_eq_zero_or_one hI0 E p with hzero | hone
    · rw [hzero]
      exact zero_le
    · obtain ⟨hcopy, hnone⟩ := (hE.2 p hp).mp hone
      have hagree : bitM j (u p) = bitM j (v p) := by
        by_contra hne
        have he := hends p hp hcopy
        have hrel := hz (u p) he.1 (v p) he.2.1 hne
        obtain ⟨a, b, hab, _hb, hpair⟩ := (system_mem_iff S hI0 s _).mp
          (μ.mem_owner hp hcopy)
        have hq : unorderedPair (u p) (v p) = mUnpair1 p := by
          dsimp [u, v]
          rw [← hpair, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
            unorderedPair_of_le hab.le]
        rw [hq] at hrel
        exact hnone ⟨z, ExpArith.lt_add_one z, hrel⟩
      rw [hone, (hA p hp).mpr ⟨hcopy, hagree⟩]
  exact ⟨z + 1, E, hE, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle zero_le) hsmall⟩

theorem concentrated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) (s : M)
    (hdom : ∀ j, S.Mem j ↔ j < exp2 s) (hT : S.Total) :
    (system S hI0 s).Concentrated :=
  (halfConcentrated S hI hI0 s hdom hT).concentrated hI0

end Pigeonhole_Principle.AllSubsetPartition
