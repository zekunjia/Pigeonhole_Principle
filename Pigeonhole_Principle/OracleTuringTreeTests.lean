module

public import Pigeonhole_Principle.OracleTuringSimulation
public import Pigeonhole_Principle.RandomnessTestEquivalence

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

variable {M : Type*} [ExpArith M]

def ProgramTree (e : M) (Z : Set M) (i j σ : M) : Prop :=
  Computes Z e (OracleProgram.packInputs ![i, j, σ]) 1

def TreeTest (e : M) (Z : Set M) : Prop :=
  Total Z e ∧ BinaryTree.ArrayBounds (ProgramTree e Z)

def Random (Y Z : Set M) : Prop :=
  ∀ e : M, TreeTest e Z → ∃ i : M, ∀ j : M, ¬ BinaryTree.IsPath (ProgramTree e Z i j) Y

def ModelsRAN (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ Z ∈ 𝒮, ∃ Y ∈ 𝒮, Random Y Z

theorem programTree_compile_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (e i j σ : M) :
    Randomness.ProgramTree (compile e) Z i j σ ↔ ProgramTree e Z i j σ :=
  computes_compile_iff hI e _ 1

theorem treeTest_compile_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z) (e : M) :
    Randomness.TreeTest (compile e) Z ↔ TreeTest e Z := by
  constructor
  · rintro ⟨ht, hb⟩
    exact ⟨(total_compile_iff hI e).mp ht,
      hb.congr (fun i j σ ↦ programTree_compile_iff hI e i j σ)⟩
  · rintro ⟨ht, hb⟩
    exact ⟨(total_compile_iff hI e).mpr ht,
      hb.congr (fun i j σ ↦ (programTree_compile_iff hI e i j σ).symm)⟩

theorem random_of_arithmetic_random {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (hY : Randomness.SourceRandom Y Z) : Random Y Z := by
  intro e he
  obtain ⟨i, hi⟩ := hY (compile e) ((treeTest_compile_iff hI e).mpr he)
  refine ⟨i, fun j hj ↦ ?_⟩
  exact hi j ((BinaryTree.isPath_congr (programTree_compile_iff hI e i j) Y).mpr hj)

theorem random_of_certificate_random {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (hY : Randomness.Rand Y Z) : Random Y Z :=
  random_of_arithmetic_random hI (hY.sourceRandom hI)

theorem modelsRAN_of_arithmetic {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    (hRan : Randomness.ModelsRAN M 𝒮) : ModelsRAN M 𝒮 := by
  intro Z hZ
  obtain ⟨Y, hY, hr⟩ := hRan Z hZ
  exact ⟨Y, hY, random_of_arithmetic_random (oracleISigma_of_rca0 hR hZ) hr⟩

end Pigeonhole_Principle.OracleTuring
