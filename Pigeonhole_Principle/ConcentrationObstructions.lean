module

public import Pigeonhole_Principle.ConcentrationDescent

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace WitnessSystem

variable {M : Type u} [ExpArith M]

def RowHalfFailureAt {m : ℕ} (S : WitnessSystem m M) (K c L d : M) : Prop :=
  c < exp2 (K * S.bound) ∧ CodedRowSum S.bound S.code K c L d ∧
    0 < seqAt L d S.bound ∧ ¬ S.RowConcentrationAt 2 K c L d

theorem not_rowHalfConcentrated_iff_exists_failure {m : ℕ} (S : WitnessSystem m M) :
    (¬ S.RowHalfConcentrated) ↔ ∃ K c L d : M, S.RowHalfFailureAt K c L d := by
  classical
  constructor
  · intro h
    simp only [RowHalfConcentrated, not_forall] at h
    obtain ⟨K, c, hc, L, d, hd, hpos, hnot⟩ := h
    exact ⟨K, c, L, d, hc, hd, hpos, by
      simpa only [RowConcentrationAt, Nat.cast_ofNat] using hnot⟩
  · rintro ⟨K, c, L, d, hc, hd, hpos, hnot⟩ hhalf
    apply hnot
    simpa only [RowConcentrationAt, Nat.cast_ofNat] using hhalf K c hc L d hd hpos

variable {n : ℕ} {N : Type u} [ExpArith N] {e : M → N}

theorem rowHalfFailureAt_map_iff (S : WitnessSystem (n + 1) M)
    (he : IsSigmaElementary (n + 2) e)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N) (K c L d : M) :
    S.RowHalfFailureAt K c L d ↔
      (S.map he).RowHalfFailureAt (e K) (e c) (e L) (e d) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  exact and_congr (he.rowCodeBound_iff S.bound K c)
    (and_congr (he.codedRowSum_iff hM0 hN0 S.bound S.code K c L d)
      (and_congr (he.rowSumPositive_iff hM0 hN0 L d S.bound)
        (not_rowConcentrationAt_map_iff he hM hN S 2 K c L d)))

end WitnessSystem

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}

theorem rowHalfFailureAt_map_of_elementary
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (S : WitnessSystem (n + 1) M)
    {K c L d : M} (hfailure : S.RowHalfFailureAt K c L d) :
    (S.map he).RowHalfFailureAt (e K) (e c) (e L) (e d) :=
  (S.rowHalfFailureAt_map_iff he hM hN K c L d).mp hfailure

theorem exists_persistent_failing_weight
    (hM : ModelsFirstOrderISigma (n + 1) M) (S : WitnessSystem (n + 1) M)
    (hnot : ¬ S.RowHalfConcentrated) :
    ∃ K c L d : M, S.RowHalfFailureAt K c L d ∧
      ∀ (N : Type u) [ExpArith N] (_hN : ModelsFirstOrderISigma (n + 1) N)
        (e : M → N) (he : IsSigmaElementary (n + 2) e),
        (S.map he).RowHalfFailureAt (e K) (e c) (e L) (e d) := by
  obtain ⟨K, c, L, d, hfailure⟩ := S.not_rowHalfConcentrated_iff_exists_failure.mp hnot
  exact ⟨K, c, L, d, hfailure,
    fun _ _ hN _ he ↦ rowHalfFailureAt_map_of_elementary hM hN he S hfailure⟩

end Pigeonhole_Principle
