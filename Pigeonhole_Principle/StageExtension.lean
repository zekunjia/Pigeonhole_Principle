module

public import Pigeonhole_Principle.StageWitnessRows
public import Pigeonhole_Principle.WitnessSystemExtensions
public import Pigeonhole_Principle.WitnessStageFormulas
public import Pigeonhole_Principle.ElementaryStageCoding
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace WitnessSystem

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]
variable {e : M → N} {S : WitnessSystem n M}

theorem IsStage.map {W D : M} (hD : S.IsStage W D)
    (he : IsSigmaElementary (n + 1) e) (hM : ModelsFirstOrderISigma n M)
    (hN0 : ModelsISigma 0 N ∅) : (S.map he).IsStage (e W) (e D) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  obtain ⟨c, _hc, hcgood⟩ := S.exists_stageWitnessRow hM hD
  have hsound : StageSoundness S.formula S.values S.bound D W W c := hcgood
  have hcomplete : StageCompleteness S.formula S.values S.bound S.code D W := by
    intro x hx hmem z hz hrel
    exact (hD.2 x hx).mpr ⟨hmem, z, hz, hrel⟩
  have hsoundN := (he.stageSoundness_transfer hM0 hN0 S.formula S.isPi
    S.values S.bound D W W c).mp hsound
  have hcompleteN := (he.stageCompleteness_transfer hM0 hN0 S.formula S.isPi
    S.values S.bound S.code D W).mp hcomplete
  have hsubsetN := (he.codedSubset_transfer hM0 hN0 S.bound D S.code).mp
    (fun x hx hbit ↦ ((hD.2 x hx).mp hbit).1)
  refine ⟨?_, ?_⟩
  · change e D < exp2 (e S.bound)
    rw [← he.map_exp2]
    exact (he.lt_iff _ _).mp hD.1
  · intro x hx
    constructor
    · intro hbit
      obtain ⟨hz, hrel⟩ := hsoundN x hx hbit
      exact ⟨hsubsetN x hx hbit, seqAt (e W) (e c) x, hz, hrel⟩
    · rintro ⟨hmem, z, hz, hrel⟩
      exact hcompleteN x hx hmem z hz hrel

theorem IsStage.of_map {W D : M} (he : IsSigmaElementary (n + 1) e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (hD : (S.map he).IsStage (e W) (e D)) : S.IsStage W D := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · apply (he.lt_iff D (exp2 S.bound)).mpr
    simpa only [he.map_exp2, map_bound] using hD.1
  · have htarget := hD.2 (e x) ((he.lt_iff x S.bound).mp hx)
    have hw : (∃ z < W, S.Rel x z) ↔
        ∃ z < e W, (S.map he).Rel (e x) z :=
      he.boundedWitness_transfer S.formula S.isPi S.values x W
    exact (he.bit_eq_one_iff hM0 hN0 D x).trans
      (htarget.trans (and_congr (he.bit_eq_one_iff hM0 hN0 S.code x).symm hw.symm))

theorem isStage_map_iff (S : WitnessSystem n M)
    (he : IsSigmaElementary (n + 1) e) (hM : ModelsFirstOrderISigma n M)
    (hN0 : ModelsISigma 0 N ∅) (W D : M) :
    S.IsStage W D ↔ (S.map he).IsStage (e W) (e D) :=
  ⟨fun h ↦ h.map he hM hN0,
    fun h ↦ IsStage.of_map he ((modelsFirstOrderISigma_iff 0 M).mp hM.zero) hN0 h⟩

theorem IsRemaining.map {W E : M} (hE : S.IsRemaining W E)
    (he : IsSigmaElementary (n + 1) e) (hM : ModelsFirstOrderISigma n M)
    (hN0 : ModelsISigma 0 N ∅) : (S.map he).IsRemaining (e W) (e E) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  obtain ⟨D, hD⟩ := S.stage_exists hM W
  have hDtarget := hD.map he hM hN0
  have hcomp : ∀ x < S.bound,
      bitM E x = 1 ↔ bitM S.code x = 1 ∧ ¬ bitM D x = 1 := by
    intro x hx
    rw [hE.2 x hx, hD.2 x hx]
    constructor
    · rintro ⟨ha, hnot⟩
      exact ⟨ha, fun h ↦ hnot h.2⟩
    · rintro ⟨ha, hnot⟩
      exact ⟨ha, fun h ↦ hnot ⟨ha, h⟩⟩
  have hcompN := (he.codedComplement_transfer hM0 hN0 S.bound S.code D E).mp hcomp
  refine ⟨?_, ?_⟩
  · change e E < exp2 (e S.bound)
    rw [← he.map_exp2]
    exact (he.lt_iff _ _).mp hE.1
  · intro x hx
    have h := hcompN x hx
    rw [hDtarget.2 x hx] at h
    change bitM (e E) x = 1 ↔
      bitM (e S.code) x = 1 ∧ ¬ ∃ z < e W, (S.map he).Rel x z
    simp only [map_code] at h
    exact h.trans ⟨fun ⟨ha, hnot⟩ ↦ ⟨ha, fun hw ↦ hnot ⟨ha, hw⟩⟩,
      fun ⟨ha, hnot⟩ ↦ ⟨ha, fun hw ↦ hnot hw.2⟩⟩

theorem IsRemaining.of_map {W E : M} (he : IsSigmaElementary (n + 1) e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (hE : (S.map he).IsRemaining (e W) (e E)) : S.IsRemaining W E := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · apply (he.lt_iff E (exp2 S.bound)).mpr
    simpa only [he.map_exp2, map_bound] using hE.1
  · have htarget := hE.2 (e x) ((he.lt_iff x S.bound).mp hx)
    have hw : (∃ z < W, S.Rel x z) ↔
        ∃ z < e W, (S.map he).Rel (e x) z :=
      he.boundedWitness_transfer S.formula S.isPi S.values x W
    exact (he.bit_eq_one_iff hM0 hN0 E x).trans
      (htarget.trans
        (and_congr (he.bit_eq_one_iff hM0 hN0 S.code x).symm (not_congr hw.symm)))

theorem isRemaining_map_iff (S : WitnessSystem n M)
    (he : IsSigmaElementary (n + 1) e) (hM : ModelsFirstOrderISigma n M)
    (hN0 : ModelsISigma 0 N ∅) (W E : M) :
    S.IsRemaining W E ↔ (S.map he).IsRemaining (e W) (e E) :=
  ⟨fun h ↦ h.map he hM hN0,
    fun h ↦ IsRemaining.of_map he ((modelsFirstOrderISigma_iff 0 M).mp hM.zero) hN0 h⟩

end WitnessSystem

end Pigeonhole_Principle
