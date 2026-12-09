module

public import Pigeonhole_Principle.ConcentrationTransfer
public import Pigeonhole_Principle.IndividualConcentrationResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace WitnessSystem

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]
  {e : M → N} (he : IsSigmaElementary (n + 2) e)
  (hM : ModelsFirstOrderISigma (n + 1) M)
  (hN : ModelsFirstOrderISigma (n + 1) N)
  (S : WitnessSystem (n + 1) M)

include hM hN

theorem RowHalfConcentrated.of_map (hhalf : (S.map he).RowHalfConcentrated) :
    S.RowHalfConcentrated := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  intro K c hc L d hd hpos
  have hcN := (he.rowCodeBound_iff S.bound K c).mp hc
  have hdN := (he.codedRowSum_iff hM0 hN0 S.bound S.code K c L d).mp hd
  have hposN := (he.rowSumPositive_iff hM0 hN0 L d S.bound).mp hpos
  have ht : (S.map he).RowConcentrationAt 2 (e K) (e c) (e L) (e d) := by
    simpa only [RowConcentrationAt, Nat.cast_ofNat] using
      hhalf (e K) (e c) hcN (e L) (e d) hdN hposN
  have hs := (S.rowConcentrationAt_map_iff he hM hN 2 K c L d).mpr ht
  simpa only [RowConcentrationAt, Nat.cast_ofNat] using hs

theorem RowConcentrated.of_map (hconc : (S.map he).RowConcentrated) :
    S.RowConcentrated := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  intro K c hc L d hd hpos k hk
  have hcN := (he.rowCodeBound_iff S.bound K c).mp hc
  have hdN := (he.codedRowSum_iff hM0 hN0 S.bound S.code K c L d).mp hd
  have hposN := (he.rowSumPositive_iff hM0 hN0 L d S.bound).mp hpos
  exact (S.rowConcentrationAt_map_iff he hM hN k K c L d).mpr
    (hconc (e K) (e c) hcN (e L) (e d) hdN hposN k hk)

theorem HalfConcentrated.of_map (hhalf : (S.map he).HalfConcentrated) :
    S.HalfConcentrated := by
  have hs := RowHalfConcentrated.of_map he hM hN S (hhalf.rowHalfConcentrated hN)
  exact hs.halfConcentrated ((modelsFirstOrderISigma_iff 0 M).mp hM.zero)

theorem Concentrated.of_map (hconc : (S.map he).Concentrated) : S.Concentrated := by
  have hs := RowConcentrated.of_map he hM hN S (hconc.rowConcentrated hN)
  exact hs.concentrated ((modelsFirstOrderISigma_iff 0 M).mp hM.zero)

theorem not_rowConcentrationAt_map_iff (k : ℕ) (K c L d : M) :
    (¬ S.RowConcentrationAt k K c L d) ↔
      ¬ (S.map he).RowConcentrationAt k (e K) (e c) (e L) (e d) :=
  not_congr (S.rowConcentrationAt_map_iff he hM hN k K c L d)

end WitnessSystem

end Pigeonhole_Principle
