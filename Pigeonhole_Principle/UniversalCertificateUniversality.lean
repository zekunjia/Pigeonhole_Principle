module

public import Pigeonhole_Principle.UniversalCertificateGoodBounds

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem Test.exists_universal_certificate (Z : Set M)
    (hI : ModelsOracleISigma 1 M Z) {e i σ w : M}
    (ht : Randomness.Test e Z) (hc : Randomness.Cert e Z (i + e + 2) σ w) :
    ∃ z : M, Randomness.Cert (universalIndex.eval Fin.elim0) Z i σ z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨q, hq, hgood⟩ := Test.exists_good_bound Z hI ht (i + e + 2) (mPair σ w)
  refine ⟨universalWitness e w (mPair σ w) q,
    (universalIndex_spec Z hI i σ _).mpr ?_⟩
  intro v
  simp only [UniversalMatrix, witnessPair_universalWitness hI0,
    witnessOriginal_universalWitness hI0, witnessBound_universalWitness hI0,
    witnessProgram_universalWitness hI0]
  exact ⟨trivial, hq, hgood, hc v⟩

theorem Test.component_subset_universal (Z : Set M)
    (hI : ModelsOracleISigma 1 M Z) {e i : M} (ht : Randomness.Test e Z) (Y : Set M) :
    Randomness.Component e Z (i + e + 2) Y →
      Randomness.Component (universalIndex.eval Fin.elim0) Z i Y := by
  rintro ⟨σ, w, hpre, hc⟩
  obtain ⟨z, hz⟩ := Test.exists_universal_certificate Z hI ht hc
  exact ⟨σ, z, hpre, hz⟩

end Pigeonhole_Principle.Certificate

namespace Pigeonhole_Principle.Randomness

universe u

variable {M : Type u} [ExpArith M]

theorem rand_iff_avoidUniversal (Z : Set M) (hI : ModelsOracleISigma 1 M Z)
    (Y : Set M) :
    Rand Y Z ↔ ∃ i : M,
      ¬ Component (Certificate.universalIndex.eval Fin.elim0) Z i Y := by
  constructor
  · intro hr
    exact hr _ (Certificate.universalIndex_isTest Z hI)
  · rintro ⟨i, hi⟩ e he
    exact ⟨i + e + 2, fun hc ↦ hi (Certificate.Test.component_subset_universal Z hI he Y hc)⟩

end Pigeonhole_Principle.Randomness
