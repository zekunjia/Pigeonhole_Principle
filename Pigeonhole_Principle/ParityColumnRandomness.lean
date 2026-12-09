module

public import Pigeonhole_Principle.BinaryColumnPullback
public import Pigeonhole_Principle.RandomnessTestEquivalence

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M] {R Z : Set M}

theorem Rand.parity (hI : ModelsOracleISigma 1 M Z) (hR : Amenable R)
    (hr : Rand R Z) {b : ℕ} (hb : b = 0 ∨ b = 1) : Rand (paritySet b R) Z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hcol : Amenable (paritySet b R) := hR.parity hI0 hb
  intro e ht
  let T : M → M → M → Prop := Certificate.TreeArray OracleProgram.rejectionFormula Z e
  have hbounds : BinaryTree.ArrayBounds T :=
    Certificate.Test.treeArray_bounds hI OracleProgram.rejectionFormula_delta0 ht
  have hdef : OracleDelta0Definable Z
      (fun v : Fin 3 → M ↦ T (v 0) (v 1) (v 2)) := by
    exact ((Certificate.treeArray_definable hI0 OracleProgram.rejectionFormula
      OracleProgram.rejectionFormula_delta0 Z).comp
      ![fun _ : Fin 3 → M ↦ e, fun v ↦ v 0, fun v ↦ v 1, fun v ↦ v 2]
      (by intro j; fin_cases j
          · exact .const e
          · exact .var 0
          · exact .var 1
          · exact .var 2)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨f, hf, heq⟩ := (hbounds.column hI0 hb).exists_program
    (BinaryTree.columnArray_definable hI0 b hdef) hI
  obtain ⟨i, hi⟩ := hr.sourceRandom hI f hf
  refine ⟨i, fun hc ↦ ?_⟩
  obtain ⟨j, hj⟩ := (Certificate.treeArray_component_iff hI0 hcol).mpr hc
  have hp : BinaryTree.IsPath (BinaryTree.ColumnArray b T i j) R :=
    hj.column_pullback hI0 hb hR
  exact hi j ((BinaryTree.isPath_congr (heq i j) R).mpr hp)

theorem Rand.even (hI : ModelsOracleISigma 1 M Z) (hR : Amenable R)
    (hr : Rand R Z) : Rand (OracleEven R) Z := by
  simpa only [paritySet_zero] using hr.parity hI hR (Or.inl rfl : 0 = 0 ∨ 0 = 1)

theorem Rand.odd (hI : ModelsOracleISigma 1 M Z) (hR : Amenable R)
    (hr : Rand R Z) : Rand (OracleOdd R) Z := by
  simpa only [paritySet_one] using hr.parity hI hR (Or.inr rfl : 1 = 0 ∨ 1 = 1)

end Pigeonhole_Principle.Randomness
