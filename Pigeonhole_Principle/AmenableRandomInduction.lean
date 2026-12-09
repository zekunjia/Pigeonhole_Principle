module

public import Pigeonhole_Principle.OpenApproximationTruthMasks
public import Pigeonhole_Principle.TreeEscapeKraft
public import Pigeonhole_Principle.BoundedTruthInduction

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree

universe u

variable {M : Type u} [ExpArith M] {Z Y : Set M}

theorem Rand.exMatrix_truth_masks (hr : Rand Y Z)
    (hI : ModelsOracleISigma 1 M Z) (hY : Amenable Y)
    {p : ℕ} {θ : OracleFormula (p + 2)} (hθ : θ.IsSigma0)
    (params : Fin p → M) (a : M) :
    ∃ A < exp2 a, ∀ e < a, bitM A e = 1 ↔
      ∃ w : M, OracleHolds θ (Fin.snoc (Fin.snoc params e) w) (OracleSetJoin Z Y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨q, hq, hcert⟩ := exists_treeEscapeTest hI
    (openApproxTree_definable hI0 hθ params Z) (openApproxTree_isTree hI0 hθ params Z)
  obtain ⟨i, hi⟩ := hr q hq
  apply truth_masks_of_avoids_treeEscape hI hY hθ params i ?_ a
  intro σ w hσ hreq
  exact hi ⟨σ, w, hσ, (hcert i σ w).mpr hreq⟩

theorem Rand.sigma1_truth_masks (hr : Rand Y Z)
    (hI : ModelsOracleISigma 1 M Z) (hY : Amenable Y)
    {p : ℕ} {φ : OracleFormula (p + 1)} (hφ : φ.IsSigma 1)
    (params : Fin p → M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔
      OracleHolds φ (Fin.snoc params x) (OracleSetJoin Z Y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨θ, hθ, hθiff⟩ := exists_single_ex_of_sigma_succ hI0 hφ
  obtain ⟨A, hA, hbits⟩ := hr.exMatrix_truth_masks hI hY hθ params a
  exact ⟨A, hA, fun x hx ↦ (hbits x hx).trans
    (hθiff (Fin.snoc params x) ![OracleSetJoin Z Y]).symm⟩

theorem Rand.oracleInduction (hr : Rand Y Z)
    (hI : ModelsOracleISigma 1 M Z) (hY : Amenable Y) :
    ModelsOracleISigma 1 M (OracleSetJoin Z Y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  intro p k φ hφ params S hS hzero hstep
  let ψ : OracleFormula (p + 1) := φ.mapParams (fun _ ↦ 0)
  have hψ : ψ.IsSigma 1 := hφ.mapParams (fun _ ↦ 0)
  have hsets (j : Fin k) : S j = OracleSetJoin Z Y := Set.mem_singleton_iff.mp (hS j)
  have heq (x : M) : OracleHolds ψ (Fin.snoc params x) (OracleSetJoin Z Y) ↔
      φ.Holds (Fin.snoc params x) S := by
    change (φ.mapParams (fun _ ↦ (0 : Fin 1))).Holds (Fin.snoc params x)
      ![OracleSetJoin Z Y] ↔ _
    rw [L2Formula.holds_mapParams]
    exact φ.holds_congr (fun _ ↦ rfl) (fun j ↦ (hsets j).symm)
  apply induction_of_bounded_truth_masks hI0
    (P := fun x ↦ φ.Holds (Fin.snoc params x) S) ?_ hzero hstep
  intro a
  obtain ⟨A, hA, hbits⟩ := hr.sigma1_truth_masks hI hY hψ params a
  exact ⟨A, hA, fun x hx ↦ (hbits x hx).trans (heq x)⟩

theorem Rand.twoOracleInduction (hr : Rand Y Z)
    (hI : ModelsOracleISigma 1 M Z) (hY : Amenable Y) :
    ModelsISigma 1 M {Z, Y} := by
  have hj : ModelsOracleISigma 1 M (OracleSetJoin Z Y) := hr.oracleInduction hI hY
  apply modelsISigma_restrict_sets (OracleDeltaOneIdeal.modelsISigma hj)
  intro A hA
  rcases Set.mem_insert_iff.mp hA with hAZ | hAY
  · rw [hAZ]
    exact OracleDeltaOneSet.left_join Z Y
  · have he : A = Y := Set.mem_singleton_iff.mp hAY
    rw [he]
    exact OracleDeltaOneSet.right_join Z Y

end Pigeonhole_Principle.Randomness
