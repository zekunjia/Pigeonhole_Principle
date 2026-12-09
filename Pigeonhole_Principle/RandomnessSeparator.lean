module

public import Pigeonhole_Principle.SeparatorTests
public import Pigeonhole_Principle.RandomnessSchemes

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem modelsSeparators_of_rand (hI : ModelsFirstOrderISigma 1 M)
    {Y : Set M} (hY : Amenable Y) (hr : Rand Y ∅) : ModelsSeparators M := by
  intro φ hφ z hbad
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} (n := 1) hφ
  have hsem (u a j : M) : FOHolds φ ![u, a, j, z] ↔
      ∃ q : M, FOHolds ρ ![u, a, j, z, q] := by
    simpa only [FOHolds, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using
      hρiff M hI0 ![u, a, j, z] (emptySetAssignment M)
  obtain ⟨e, he⟩ := exists_separatorProgram hI ρ hρ z
  have ht : Test e ∅ := separatorProgram_isTest hI0
    (fun u a j q hq ↦ (hsem u a j).mpr ⟨q, hq⟩) hbad.1 he
  obtain ⟨i, hi⟩ := hr e ht
  exact hi (separatorProgram_captures hI0 hsem he hbad.2 hY i)

theorem modelsSeparators_of_sourceRandom (hI : ModelsFirstOrderISigma 1 M)
    {Y : Set M} (hY : Amenable Y) (hr : SourceRandom Y ∅) : ModelsSeparators M :=
  modelsSeparators_of_rand hI hY (hr.rand (oracleISigma_empty_of_firstOrder hI) hY)

theorem randomness_implies_separators {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    (hr : ModelsRAN M 𝒮) : ModelsSeparators M := by
  have hempty : (∅ : Set M) ∈ 𝒮 := ModelsDelta1CA.empty_mem hR.1.2
  obtain ⟨Y, hY, hYr⟩ := hr ∅ hempty
  have hI : ModelsFirstOrderISigma 1 M :=
    ModelsOracleISigma.firstOrder (oracleISigma_of_rca0 hR hempty)
  exact modelsSeparators_of_sourceRandom hI (amenable_of_rca0 hR hY) hYr

theorem separator_sentence_of_randomness {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    (hr : ModelsRAN M 𝒮) (φ : FOFormula 4) (hφ : φ.IsSigma 2) :
    FOHolds (SeparatorSyntax.sentence φ) (Fin.elim0 : Fin 0 → M) :=
  (SeparatorSyntax.sentence_iff φ).mpr (randomness_implies_separators hR hr φ hφ)

end Pigeonhole_Principle.Randomness
