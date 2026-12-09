module

public import Pigeonhole_Principle.UniversalProductTreeBounds
public import Pigeonhole_Principle.UniversalCertificateUniversality

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M] {A B Z : Set M}

theorem Rand.split_relative (hr : Rand (OracleSetJoin A B) Z)
    (hZ : ModelsOracleISigma 1 M Z)
    (hZA : ModelsOracleISigma 1 M (OracleSetJoin Z A))
    (hAB : Amenable (OracleSetJoin A B)) : Rand B (OracleSetJoin Z A) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hZ))
  obtain ⟨e, he, heq⟩ := (Certificate.productTreeArray_bounds Z hZ).exists_program
    (Certificate.productTreeArray_definable hI0 Z) hZ
  obtain ⟨i, hi⟩ := hr.sourceRandom hZ e he
  apply (rand_iff_avoidUniversal (OracleSetJoin Z A) hZA B).mpr
  refine ⟨i, ?_⟩
  rintro ⟨σ, z, hσ, hc⟩
  have hp := Certificate.productTreeArray_path_of_certificate Z A B hZA hAB hσ hc
  exact hi (mPair σ z) ((BinaryTree.isPath_congr (heq i (mPair σ z))
    (OracleSetJoin A B)).mpr hp)

end Pigeonhole_Principle.Randomness
