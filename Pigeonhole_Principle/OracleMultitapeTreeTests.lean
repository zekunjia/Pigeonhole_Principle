module

public import Pigeonhole_Principle.OracleMultitapeArithmeticCompiler
public import Pigeonhole_Principle.RandomnessTestEquivalence

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

universe u

variable {M : Type u} [ExpArith M]

def ProgramTree (r : ℕ) (e : M) (Z : Set M) (i j σ : M) : Prop :=
  Computes r Z e (OracleProgram.packInputs ![i, j, σ]) 1

def TreeTest (r : ℕ) (e : M) (Z : Set M) : Prop :=
  Total r Z e ∧ BinaryTree.ArrayBounds (ProgramTree r e Z)

def SourceRandomAt (r : ℕ) (Y Z : Set M) : Prop :=
  ∀ e : M, TreeTest r e Z → ∃ i : M, ∀ j : M,
    ¬ BinaryTree.IsPath (ProgramTree r e Z i j) Y

def ModelsRANAt (r : ℕ) (M : Type u) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ Z ∈ 𝒮, ∃ Y ∈ 𝒮, SourceRandomAt r Y Z

theorem programTree_compileToArithmetic_iff {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (r : ℕ) (e i j σ : M) :
    Randomness.ProgramTree (compileToArithmetic r e) Z i j σ ↔ ProgramTree r e Z i j σ :=
  computes_compileToArithmetic_iff hI r e _ 1

theorem treeTest_compileToArithmetic_iff {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (r : ℕ) (e : M) :
    Randomness.TreeTest (compileToArithmetic r e) Z ↔ TreeTest r e Z := by
  constructor
  · rintro ⟨ht, hb⟩
    exact ⟨(total_compileToArithmetic_iff hI r e).mp ht,
      hb.congr (fun i j σ ↦ programTree_compileToArithmetic_iff hI r e i j σ)⟩
  · rintro ⟨ht, hb⟩
    exact ⟨(total_compileToArithmetic_iff hI r e).mpr ht,
      hb.congr (fun i j σ ↦ (programTree_compileToArithmetic_iff hI r e i j σ).symm)⟩

theorem sourceRandomAt_of_arithmetic {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (r : ℕ) (hY : Randomness.SourceRandom Y Z) : SourceRandomAt r Y Z := by
  intro e he
  obtain ⟨i, hi⟩ := hY (compileToArithmetic r e) ((treeTest_compileToArithmetic_iff hI r e).mpr he)
  refine ⟨i, fun j hj ↦ ?_⟩
  exact hi j ((BinaryTree.isPath_congr (programTree_compileToArithmetic_iff hI r e i j) Y).mpr hj)

theorem sourceRandomAt_of_certificate {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (r : ℕ) (hY : Randomness.Rand Y Z) : SourceRandomAt r Y Z :=
  sourceRandomAt_of_arithmetic hI r (hY.sourceRandom hI)

theorem modelsRANAt_of_arithmetic {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    (r : ℕ) (hRan : Randomness.ModelsRAN M 𝒮) : ModelsRANAt r M 𝒮 := by
  intro Z hZ
  obtain ⟨Y, hY, hr⟩ := hRan Z hZ
  exact ⟨Y, hY, sourceRandomAt_of_arithmetic (oracleISigma_of_rca0 hR hZ) r hr⟩

end Pigeonhole_Principle.OracleMultitape
