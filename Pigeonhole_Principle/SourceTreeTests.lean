module

public import Pigeonhole_Principle.OracleCertificateCompiler
public import Pigeonhole_Principle.OracleProgramInputs
public import Pigeonhole_Principle.CertificateTreeBounds

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

namespace BinaryTree

theorem IsTree.congr {T S : M → Prop} (h : IsTree T) (heq : ∀ σ : M, T σ ↔ S σ) : IsTree S := by
  intro τ hτ
  obtain ⟨hvalid, hprefix⟩ := h τ ((heq τ).mpr hτ)
  exact ⟨hvalid, fun σ hσ ↦ (heq σ).mp (hprefix σ hσ)⟩

theorem isPath_congr {T S : M → Prop} (heq : ∀ σ : M, T σ ↔ S σ) (Y : Set M) :
    IsPath T Y ↔ IsPath S Y := by
  exact and_congr_right fun _ ↦ forall_congr' fun σ ↦ imp_congr_right fun _ ↦ heq σ

theorem ArrayBounds.congr {T S : M → M → M → Prop} (h : ArrayBounds T)
    (heq : ∀ i j σ : M, T i j σ ↔ S i j σ) : ArrayBounds S := by
  refine ⟨fun i j ↦ (h.1 i j).congr (heq i j), ?_⟩
  intro i d
  obtain ⟨L, A, hA, hbound⟩ := h.2 i d
  refine ⟨L, A, ⟨hA.1, fun u hu ↦ (hA.2 u hu).trans ?_⟩, hbound⟩
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ heq i j (mk L u)

end BinaryTree

namespace Randomness

def ProgramTree (e : M) (Z : Set M) (i j σ : M) : Prop :=
  OracleProgram.Computes Z e (OracleProgram.packInputs ![i, j, σ]) 1

def TreeTest (e : M) (Z : Set M) : Prop :=
  OracleProgram.Total e Z ∧ BinaryTree.ArrayBounds (ProgramTree e Z)

def SourceRandom (Y Z : Set M) : Prop :=
  ∀ e : M, TreeTest e Z → ∃ i : M, ∀ j : M, ¬ BinaryTree.IsPath (ProgramTree e Z i j) Y

theorem Test.exists_treeTest {Z : Set M} (hI : ModelsOracleISigma 1 M Z) {e : M}
    (ht : Test e Z) :
    ∃ f : M, TreeTest f Z ∧ ∀ i j σ : M,
      ProgramTree f Z i j σ ↔ Certificate.TreeArray OracleProgram.rejectionFormula.{u} Z e i j σ := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hrel : OracleDelta0Definable Z (fun v : Fin 3 → M ↦
      Certificate.TreeArray OracleProgram.rejectionFormula.{u} Z e (v 0) (v 1) (v 2)) :=
    ((Certificate.treeArray_definable hI0 _ OracleProgram.rejectionFormula_delta0 Z).comp
      ![fun _ : Fin 3 → M ↦ e, fun v ↦ v 0, fun v ↦ v 1, fun v ↦ v 2]
      (by intro j; fin_cases j
          · exact .const e
          · exact .var 0
          · exact .var 1
          · exact .var 2)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨p, params, φ, hφ, heq⟩ := hrel
  obtain ⟨C, hC⟩ := OracleProgram.exists_bounded_decider φ hφ
  let f := C.eval params
  have hgraph (i j σ : M) : ProgramTree f Z i j σ ↔
      Certificate.TreeArray OracleProgram.rejectionFormula.{u} Z e i j σ := by
    have hc := hC Z hI params ![i, j, σ]
    constructor
    · intro hp
      apply (heq ![i, j, σ]).mp
      apply (OracleProgram.truthValue_eq_one (M := M) _).mp
      exact hc.deterministic hI0 hp
    · intro hp
      have htrue := (heq ![i, j, σ]).mpr hp
      simpa only [ProgramTree, f,
        (OracleProgram.truthValue_eq_one (M := M) _).mpr htrue] using hc
  refine ⟨f, ⟨?_, ?_⟩, hgraph⟩
  · apply OracleProgram.total_of_packed hI0 3 (by decide)
    intro v
    exact ⟨_, hC Z hI params v⟩
  · exact (Certificate.Test.treeArray_bounds hI OracleProgram.rejectionFormula_delta0 ht).congr
      (fun i j σ ↦ (hgraph i j σ).symm)

theorem Test.exists_treeTest_same_components {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) {e : M} (ht : Test e Z) :
    ∃ f : M, TreeTest f Z ∧ ∀ (Y : Set M), Amenable Y → ∀ i : M,
      (∃ j : M, BinaryTree.IsPath (ProgramTree f Z i j) Y) ↔ Component e Z i Y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨f, hf, heq⟩ := ht.exists_treeTest hI
  refine ⟨f, hf, fun Y hY i ↦ ?_⟩
  apply Iff.trans (exists_congr fun j ↦ BinaryTree.isPath_congr (heq i j) Y)
  exact Certificate.treeArray_component_iff hI0 hY

theorem SourceRandom.rand {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (hY : Amenable Y) (hr : SourceRandom Y Z) : Rand Y Z := by
  intro e he
  obtain ⟨f, hf, hcomponents⟩ := Test.exists_treeTest_same_components hI he
  obtain ⟨i, hi⟩ := hr f hf
  refine ⟨i, fun hcaptured ↦ ?_⟩
  obtain ⟨j, hj⟩ := (hcomponents Y hY i).mpr hcaptured
  exact hi j hj

end Randomness

end Pigeonhole_Principle
