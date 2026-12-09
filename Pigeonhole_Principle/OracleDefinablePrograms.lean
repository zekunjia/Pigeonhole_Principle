module

public import Pigeonhole_Principle.SourceTreeTests

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M : Type u} [ExpArith M] {Z : Set M}

theorem OracleDelta0Definable.exists_totalDecider {q : ℕ} (hq : 0 < q)
    {P : (Fin q → M) → Prop} (hP : OracleDelta0Definable Z P)
    (hI : ModelsOracleISigma 1 M Z) :
    ∃ e : M, OracleProgram.Total e Z ∧ ∀ v : Fin q → M,
      OracleProgram.Computes Z e (OracleProgram.packInputs v) 1 ↔ P v := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨p, params, φ, hφ, heq⟩ := hP
  obtain ⟨C, hC⟩ := OracleProgram.exists_bounded_decider φ hφ
  refine ⟨C.eval params, ?_, fun v ↦ ?_⟩
  · apply OracleProgram.total_of_packed hI0 q hq
    intro v
    exact ⟨_, hC Z hI params v⟩
  · have hc := hC Z hI params v
    constructor
    · intro hp
      exact (heq v).mp ((OracleProgram.truthValue_eq_one (M := M) _).mp
        (hc.deterministic hI0 hp))
    · intro hp
      simpa only [(OracleProgram.truthValue_eq_one (M := M) _).mpr ((heq v).mpr hp)] using hc

namespace BinaryTree

theorem ArrayBounds.exists_program {T : M → M → M → Prop}
    (hT : ArrayBounds T)
    (hD : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ T (v 0) (v 1) (v 2)))
    (hI : ModelsOracleISigma 1 M Z) :
    ∃ e : M, Randomness.TreeTest e Z ∧ ∀ i j σ : M,
      Randomness.ProgramTree e Z i j σ ↔ T i j σ := by
  obtain ⟨e, ht, heq⟩ := hD.exists_totalDecider (by decide) hI
  have hgraph (i j σ : M) : Randomness.ProgramTree e Z i j σ ↔ T i j σ :=
    heq ![i, j, σ]
  exact ⟨e, ⟨ht, hT.congr (fun i j σ ↦ (hgraph i j σ).symm)⟩, hgraph⟩

end BinaryTree

end Pigeonhole_Principle
