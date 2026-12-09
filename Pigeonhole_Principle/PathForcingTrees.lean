module

public import Pigeonhole_Principle.RandomnessTestAvoidanceTree
public import Pigeonhole_Principle.RegularizeTree

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness
universe u
variable {M : Type u} [ExpArith M] {Z : Set M}

theorem exists_controlled_tree (hi : ModelsOracleISigma 1 M Z) {T : M → Prop}
    (ht : IsTree T) (hp : OraclePiDefinable 2 Z (fun v : Fin 1 → M ↦ T (v 0)))
    (density : HalfSyntax.HalfLevels T) :
    ∃ U : M → Prop, IsTree U ∧
      OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ U (v 0)) ∧
      (∀ l, ∃ A, IsLevelMask U l A ∧ exp2 l ≤ 4*cardMask (exp2 l) A) ∧
      ∀ Y, IsPath U Y → IsPath T Y ∧ IsPath (safeAt Z 2) Y := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hi.zero)
  obtain ⟨V,tV,dV,large,hV⟩ := regularize_tree hi ht hp density
  let U := fun s ↦ V s ∧ safeAt Z 2 s
  refine ⟨U,?_,dV.and (safeAt_sigma Z 2 hi),?_,?_⟩
  · intro s h
    exact ⟨(tV _ h.1).1,fun ρ hρ ↦ ⟨(tV _ h.1).2 _ hρ,(safeAt_tree Z 2 _ h.2).2 _ hρ⟩⟩
  · intro l
    let N := exp2 l
    obtain ⟨A,hA,ha⟩ := large l
    obtain ⟨B,hB,loss,hBl,hls⟩ := safeAt_level (2:M) hi l
    obtain ⟨F,_,hF,full⟩ := exists_full_mask h0 N
    obtain ⟨C,hC⟩ := exists_maskDifference h0 N F B
    have c : cardMask N C = loss := add_left_cancel
      ((hC.card h0 (fun j hj _ ↦ full j hj)).trans (hF.trans hBl.symm))
    obtain ⟨D,hD⟩ := exists_maskDifference h0 N A B
    obtain ⟨I,hI⟩ := exists_maskDifference h0 N A D
    have total := hI.card h0 hD.subset_left
    have dc : MaskSubset N D C := fun j hj hjD ↦
      (hC.2 j hj).mpr ⟨full j hj,((hD.2 j hj).mp hjD).2⟩
    have hf : exp2 (2:M) = 4 := by rw [← one_add_one_eq_two, exp2_add, exp2_one]; norm_num
    rw [hf] at hls
    have small : 4*cardMask N D ≤ N :=
      (mul_le_mul_of_nonneg_left (dc.card_le h0) zero_le).trans (by rwa [c])
    refine ⟨I,⟨hI.1,fun j hj ↦ ?_⟩,?_⟩
    · simp only [hI.2 j hj,ne_eq,hD.2 j hj,hA.2 j hj,hB.2 j hj]
      change (_ ∧ ¬(_ ∧ ¬_)) ↔ (_ ∧ _)
      tauto
    · change N ≤ 4*cardMask N I
      rw [←total] at ha
      have hh := add_le_add ha ha
      have addN : N + N ≤ N + 4*cardMask N I := calc
        _ ≤ _ := hh
        _ = 4*cardMask N D + 4*cardMask N I := by ring
        _ ≤ _ := add_le_add_left small _
      exact le_of_add_le_add_left addN
  · intro Y hY
    exact ⟨(hV Y).mp ⟨hY.1,fun s hs ↦ (hY.2 _ hs).1⟩,
      ⟨hY.1,fun s hs ↦ (hY.2 _ hs).2⟩⟩

end Pigeonhole_Principle.HalfMeasureTrees
