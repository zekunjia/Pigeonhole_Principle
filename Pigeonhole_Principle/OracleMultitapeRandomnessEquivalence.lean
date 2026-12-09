module

public import Pigeonhole_Principle.OracleMultitapeTreeTests
public import Pigeonhole_Principle.OracleProgramTuringCompiler

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open BinaryString

universe u

variable {M : Type u} [ExpArith M]

def SourceRandom (Y Z : Set M) : Prop := SourceRandomAt arithmeticTapeCount.{u} Y Z

/-- For each set Z in the model, the model contains a set that is 2-random relative to Z. -/
def ModelsRAN (M : Type u) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ Z ∈ 𝒮, ∃ Y ∈ 𝒮, SourceRandom Y Z

theorem programTree_compileFromArithmetic_iff {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (e i j σ : M) :
    ProgramTree arithmeticTapeCount.{u} (compileFromArithmetic e) Z i j σ ↔
      Randomness.ProgramTree e Z i j σ :=
  computes_compileFromArithmetic_iff hI e _ 1

theorem treeTest_compileFromArithmetic_iff {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (e : M) :
    TreeTest arithmeticTapeCount.{u} (compileFromArithmetic e) Z ↔ Randomness.TreeTest e Z := by
  constructor
  · rintro ⟨ht, hb⟩
    exact ⟨(total_compileFromArithmetic_iff hI e).mp ht,
      hb.congr (fun i j σ ↦ programTree_compileFromArithmetic_iff hI e i j σ)⟩
  · rintro ⟨ht, hb⟩
    exact ⟨(total_compileFromArithmetic_iff hI e).mpr ht,
      hb.congr (fun i j σ ↦ (programTree_compileFromArithmetic_iff hI e i j σ).symm)⟩

theorem sourceRandom_iff_arithmetic {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z) :
    SourceRandom Y Z ↔ Randomness.SourceRandom Y Z := by
  constructor
  · intro hY e he
    obtain ⟨i, hi⟩ := hY (compileFromArithmetic e) ((treeTest_compileFromArithmetic_iff hI e).mpr he)
    refine ⟨i, fun j hj ↦ ?_⟩
    exact hi j ((BinaryTree.isPath_congr (programTree_compileFromArithmetic_iff hI e i j) Y).mpr hj)
  · exact sourceRandomAt_of_arithmetic hI arithmeticTapeCount.{u}

theorem sourceRandom_iff_all_tape_counts {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z) :
    SourceRandom Y Z ↔ ∀ r : ℕ, SourceRandomAt r Y Z := by
  constructor
  · intro hY r
    exact sourceRandomAt_of_arithmetic hI r ((sourceRandom_iff_arithmetic hI).mp hY)
  · intro hY
    exact hY arithmeticTapeCount.{u}

theorem sourceRandom_iff_certificate {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (hY : Amenable Y) : SourceRandom Y Z ↔ Randomness.Rand Y Z :=
  (sourceRandom_iff_arithmetic hI).trans (Randomness.rand_iff_sourceRandom hI hY).symm

theorem modelsRAN_iff_arithmetic {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮) :
    ModelsRAN M 𝒮 ↔ Randomness.ModelsRAN M 𝒮 := by
  constructor
  · intro h Z hZ
    obtain ⟨Y, hY, hr⟩ := h Z hZ
    exact ⟨Y, hY, (sourceRandom_iff_arithmetic (oracleISigma_of_rca0 hR hZ)).mp hr⟩
  · intro h Z hZ
    obtain ⟨Y, hY, hr⟩ := h Z hZ
    exact ⟨Y, hY, (sourceRandom_iff_arithmetic (oracleISigma_of_rca0 hR hZ)).mpr hr⟩

theorem modelsRAN_iff_certificate {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮) :
    ModelsRAN M 𝒮 ↔ Randomness.ModelsCertificateRAN M 𝒮 :=
  (modelsRAN_iff_arithmetic hR).trans (Randomness.modelsRAN_iff_certificateRAN hR)

end Pigeonhole_Principle.OracleMultitape

namespace Pigeonhole_Principle

open BinaryString

universe u

variable {M : Type u} [ExpArith M]

/-- Over RCA₀, a set is 2-random relative to an oracle exactly when it passes every relative
randomness test presented by certificates for finite binary strings. -/
theorem certificate_random_iff_multitape_tree_random {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    {Y Z : Set M} (hY : Y ∈ 𝒮) (hZ : Z ∈ 𝒮) :
    Randomness.Rand Y Z ↔ OracleMultitape.SourceRandom Y Z :=
  (OracleMultitape.sourceRandom_iff_certificate (oracleISigma_of_rca0 hR hZ)
    (amenable_of_rca0 hR hY)).symm

end Pigeonhole_Principle
