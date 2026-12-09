module

public import Pigeonhole_Principle.OracleTreeGoodLevels
public import Pigeonhole_Principle.OraclePiCertificateCompiler

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString OracleProgram

universe u

variable {M : Type u} [ExpArith M]

def TreeRequestMatrix (Z : Set M) (p i σ w t A L' t' A' : M) : Prop :=
  LevelRun Z p (i + 1) (mUnpair1 w) (length σ) t A →
    bitM A (value σ) = 1 ∧
      (length σ ≤ L' → LevelRun Z p (i + 1) (mUnpair1 w) L' t' A' →
        exp2 (i + 3 + mUnpair1 w) * cardMask (exp2 (length σ)) A * exp2 L' ≤
          exp2 (i + 3 + mUnpair1 w) * cardMask (exp2 L') A' * exp2 (length σ) +
            exp2 (length σ) * exp2 L')

def TreeRequest (Z : Set M) (p i σ w : M) : Prop :=
  (Valid σ ∧ length σ = mUnpair2 w) ∧
    ∀ t A L' t' A' : M, TreeRequestMatrix Z p i σ w t A L' t' A'

theorem treeRequestMatrix_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (p : M) :
    OracleDelta0Definable Z (fun v : Fin 8 → M ↦
      TreeRequestMatrix Z p (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  have hfirst : OracleDelta0Definable Z (fun v : Fin 8 → M ↦
      LevelRun Z p (v 0 + 1) (mUnpair1 (v 2)) (length (v 1)) (v 3) (v 4)) :=
    ((levelRun_definable hI0 Z).comp
      ![fun _ : Fin 8 → M ↦ p, fun v ↦ v 0 + 1, fun v ↦ mUnpair1 (v 2),
        fun v ↦ length (v 1), fun v ↦ v 3, fun v ↦ v 4]
      (by intro j; fin_cases j
          · exact .const p
          · exact (Delta0Function.var 0).add (.const 1)
          · exact .unpairLeft hI0 (.var 2)
          · exact .unpairLeft hI0 (.var 1)
          · exact .var 3
          · exact .var 4)).congr (fun _ ↦ Iff.rfl)
  have hsecond : OracleDelta0Definable Z (fun v : Fin 8 → M ↦
      LevelRun Z p (v 0 + 1) (mUnpair1 (v 2)) (v 5) (v 6) (v 7)) :=
    ((levelRun_definable hI0 Z).comp
      ![fun _ : Fin 8 → M ↦ p, fun v ↦ v 0 + 1, fun v ↦ mUnpair1 (v 2),
        fun v ↦ v 5, fun v ↦ v 6, fun v ↦ v 7]
      (by intro j; fin_cases j
          · exact .const p
          · exact (Delta0Function.var 0).add (.const 1)
          · exact .unpairLeft hI0 (.var 2)
          · exact .var 5
          · exact .var 6
          · exact .var 7)).congr (fun _ ↦ Iff.rfl)
  have hm : Delta0Function (fun v : Fin 8 → M ↦ v 0 + 3 + mUnpair1 (v 2)) :=
    ((Delta0Function.var 0).add (.const 3)).add (.unpairLeft hI0 (.var 2))
  have hl : Delta0Function (fun v : Fin 8 → M ↦ length (v 1)) := .unpairLeft hI0 (.var 1)
  have hA : Delta0Function (fun v : Fin 8 → M ↦ cardMask (exp2 (length (v 1))) (v 4)) :=
    .card hI0 hl.exp2 (.var 4)
  have hA' : Delta0Function (fun v : Fin 8 → M ↦ cardMask (exp2 (v 5)) (v 7)) :=
    .card hI0 (Delta0Function.var 5).exp2 (.var 7)
  have hineq := ((hm.exp2.mul hA).mul (Delta0Function.var 5).exp2).le
    (((hm.exp2.mul hA').mul hl.exp2).add (hl.exp2.mul (Delta0Function.var 5).exp2))
  have hbit : OracleDelta0Definable Z (fun v : Fin 8 → M ↦ bitM (v 4) (value (v 1)) = 1) :=
    .of_delta0 ((Delta0Function.bit hI0 (.var 4) (.unpairRight hI0 (.var 1))).eq (.const 1))
  have hle : OracleDelta0Definable Z (fun v : Fin 8 → M ↦ length (v 1) ≤ v 5) :=
    .of_delta0 (hl.le (.var 5))
  exact hfirst.imp (hbit.and (hle.imp (hsecond.imp (.of_delta0 hineq))))

theorem treeRequest_pi1 (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (p : M) :
    OraclePiDefinable 1 Z (fun v : Fin 3 → M ↦ TreeRequest Z p (v 0) (v 1) (v 2)) := by
  have hm : OraclePiDefinable 1 Z (fun v : Fin 8 → M ↦
      TreeRequestMatrix Z p (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) :=
    OracleArithDefinable.of_delta0 (treeRequestMatrix_definable hI0 Z p)
  have hall := OraclePiDefinable.all (OraclePiDefinable.all (OraclePiDefinable.all
    (OraclePiDefinable.all (OraclePiDefinable.all hm))))
  have hv : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ Valid (v 1)) :=
    .of_delta0 (((valid_definable hI0).reindex ![1]).congr (fun _ ↦ Iff.rfl))
  have hl : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ length (v 1) = mUnpair2 (v 2)) :=
    .of_delta0 ((Delta0Function.unpairLeft hI0 (.var 1)).eq (.unpairRight hI0 (.var 2)))
  exact (hall.and_delta0 (hv.and hl)).congr (fun _ ↦ and_comm)

theorem treeRequest_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p : M} (ht : Total p Z) (i σ w : M) :
    TreeRequest Z p i σ w ↔
      (Valid σ ∧ length σ = mUnpair2 w) ∧
        TreeUnion p Z (i + 1) (mUnpair1 w) σ ∧
          BinaryTree.GoodLevel (TreeUnion p Z (i + 1) (mUnpair1 w))
            (i + 3 + mUnpair1 w) (length σ) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  constructor
  · rintro ⟨hvalid, hreq⟩
    obtain ⟨t, A, hrun⟩ := exists_levelRun hI ht (i + 1) (mUnpair1 w) (length σ)
    have hbit := (hreq t A 0 0 0 hrun).1
    have hmem := ((hrun.correct hI0).2 (value σ) hvalid.1).mp hbit
    rw [mk_length_value hI0] at hmem
    refine ⟨hvalid, hmem, fun B hB L' hLL' B' hB' ↦ ?_⟩
    obtain ⟨t', A', hrun'⟩ := exists_levelRun hI ht (i + 1) (mUnpair1 w) L'
    exact (hreq t B L' t' B' (hrun.congr_mask hI0 hB)).2 hLL'
      (hrun'.congr_mask hI0 hB')
  · rintro ⟨hvalid, hmem, hgood⟩
    refine ⟨hvalid, fun t A L' t' A' hrun ↦ ⟨?_, ?_⟩⟩
    · apply ((hrun.correct hI0).2 (value σ) hvalid.1).mpr
      simpa only [mk_length_value hI0] using hmem
    · intro hLL' hrun'
      exact hgood A (hrun.isLevelMask hI0) L' hLL' A' (hrun'.isLevelMask hI0)

theorem exists_treeCertificateProgram {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (p : M) : ∃ e : M, ∀ i σ w : M, Cert e Z i σ w ↔ TreeRequest Z p i σ w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  exact OraclePiDefinable.exists_certificateProgram hI (treeRequest_pi1 hI0 Z p)

theorem treeRequest_covers_path {Z Y : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p : M} (ht : Total p Z) {i j : M}
    (hpath : BinaryTree.IsPath (ProgramTree p Z (i + 1) j) Y) :
    ∃ σ w : M, PrefixSet σ Y ∧ TreeRequest Z p i σ w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨L, hgood⟩ := exists_good_treeUnion_level hI ht (i + 1) j (i + 3 + j)
  obtain ⟨σ, hσL, hσY⟩ := hpath.1 L
  refine ⟨σ, mPair j L, hσY, (treeRequest_iff hI ht i σ _).mpr ?_⟩
  simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact ⟨⟨hσY.1, hσL⟩, ⟨j, ExpArith.lt_add_one j, hpath.2 σ hσY⟩, hσL.symm ▸ hgood⟩

end Pigeonhole_Principle.Randomness
