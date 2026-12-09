module

public import Pigeonhole_Principle.OracleTreeLevelRuns
public import Pigeonhole_Principle.OracleDensityGoodLevels
public import Pigeonhole_Principle.TreeLevelCounting

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

namespace BinaryTree

theorem IsLevelMask.card_eq (hI0 : ModelsISigma 0 M ∅) {T : M → Prop} {L A B : M}
    (hA : IsLevelMask T L A) (hB : IsLevelMask T L B) :
    cardMask (exp2 L) A = cardMask (exp2 L) B := by
  apply cardMask_congr hI0
  intro x hx
  exact bitM_eq_of_one_iff hI0 A B x ((hA.2 x hx).trans (hB.2 x hx).symm)

end BinaryTree

namespace OracleProgram

theorem LevelRun.isLevelMask {Z : Set M} (hI0 : ModelsISigma 0 M ∅)
    {p i d L t A : M} (h : LevelRun Z p i d L t A) :
    BinaryTree.IsLevelMask (Randomness.TreeUnion p Z i d) L A := h.correct hI0

theorem LevelRun.congr_mask {Z : Set M} (hI0 : ModelsISigma 0 M ∅)
    {p i d L t A B : M} (h : LevelRun Z p i d L t A)
    (hB : BinaryTree.IsLevelMask (Randomness.TreeUnion p Z i d) L B) :
    LevelRun Z p i d L t B := by
  refine ⟨h.1, h.2.1, hB.1, fun x hx ↦ ?_⟩
  exact (hB.2 x hx).trans (((h.correct hI0).2 x hx).symm.trans (h.2.2.2 x hx))

theorem LevelCount.card_eq {Z : Set M} (hI0 : ModelsISigma 0 M ∅)
    {p i d L c A : M} (h : LevelCount Z p i d L c)
    (hA : BinaryTree.IsLevelMask (Randomness.TreeUnion p Z i d) L A) :
    cardMask (exp2 L) A = c := by
  obtain ⟨t, B, hB, hc⟩ := h
  exact (hA.card_eq hI0 (hB.isLevelMask hI0)).trans hc

theorem levelCount_of_mask {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p : M} (ht : Total p Z) {i d L A : M}
    (hA : BinaryTree.IsLevelMask (Randomness.TreeUnion p Z i d) L A) :
    LevelCount Z p i d L (cardMask (exp2 L) A) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨t, B, hB⟩ := exists_levelRun hI ht i d L
  exact ⟨t, A, hB.congr_mask hI0 hA, rfl⟩

theorem exists_good_treeUnion_level {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p : M} (ht : Total p Z) (i d m : M) :
    ∃ L : M, BinaryTree.GoodLevel (Randomness.TreeUnion p Z i d) m L := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hR : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ LevelCount Z p i d (v 0) (v 1)) :=
    (OracleSigmaDefinable.comp (levelCount_sigma1 hI0 Z)
      ![fun _ : Fin 2 → M ↦ p, fun _ ↦ i, fun _ ↦ d, fun v ↦ v 0, fun v ↦ v 1]
      (by intro j; fin_cases j
          · exact .const p
          · exact .const i
          · exact .const d
          · exact .var 0
          · exact .var 1)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨L, c, hc, hgood⟩ := exists_good_level_of_sigma1 hI hR (levelCount_total hI ht i d) m
  refine ⟨L, fun A hA L' hLL' B hB ↦ ?_⟩
  have hAeq := hc.card_eq hI0 hA
  rw [hAeq]
  exact hgood L' hLL' _ (levelCount_of_mask hI ht hB)

end OracleProgram

end Pigeonhole_Principle
