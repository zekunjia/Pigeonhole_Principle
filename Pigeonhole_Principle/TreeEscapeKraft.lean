module

public import Pigeonhole_Principle.TreeEscapeRequests
public import Pigeonhole_Principle.TreeLossCoding
public import Pigeonhole_Principle.OracleTreeLevelRows
public import Pigeonhole_Principle.UniversalCertificateVerification

@[expose] public section

namespace Pigeonhole_Principle.BinaryTree

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M] {Z : Set M}

theorem treeEscape_kraft (hI : ModelsOracleISigma 1 M Z)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1)))
    (htree : ∀ e : M, IsTree (T e)) (i K c W d k : M)
    (hlist : IsPrefixFreeList K c k)
    (hreq : ∀ h < k, TreeEscapeRequest T i (seqAt K c h) (seqAt W d h)) :
    KraftBound i K c k := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  let owner : M → M := fun h ↦ mUnpair1 (seqAt W d h)
  let rho : M → M := fun h ↦ restrict (seqAt K c h) (mUnpair2 (seqAt W d h))
  have howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)) :=
    .unpairLeft hI0 (.seq hI0 (.const W) (.const d) (.var 0))
  have hrho : Delta0Function (fun v : Fin 1 → M ↦ rho (v 0)) :=
    restrict_delta0 hI0 (.seq hI0 (.const K) (.const c) (.var 0))
      (.unpairRight hI0 (.seq hI0 (.const W) (.const d) (.var 0)))
  obtain ⟨K', c', _hc', hcodes⟩ := hrho.exists_interval_code hI0 k
  have hcode (h : M) (hh : h < k) : seqAt K' c' h = rho h := hcodes h hh
  have hE (h : M) (_hh : h < k) : owner h < exp2 W :=
    lt_of_le_of_lt (mUnpair1_le hI0 _) (seqAt_lt hI0 W d h)
  apply Certificate.kraftBound_mono (show i ≤ i + 1 from le_self_add)
  apply grouped_kraft_bound hI0 (i + 1) K c k (exp2 W) owner howner hlist hE
  intro e he L hL A hA
  obtain ⟨J, hJ, hJs⟩ := exists_sigma_tree_level_rows hI (.of_delta0 hT) (exp2 W) L
  obtain ⟨G, _hG, hGs⟩ := exists_groupLossMasks hI0 K' c' k L (exp2 W)
    owner howner T J hJ hJs
  have hLrho : ListLengthBound K' c' k L := by
    intro h hh
    rw [hcode h hh]
    exact (length_restrict hI0 _ _).le.trans ((hreq h hh).1.2.1.trans (hL h hh))
  have hbudget : exp2 (i + e + 2) * cardMask (exp2 L) (G e) ≤ exp2 L := by
    apply group_loss_budget hI0 (htree e) K' c' k L e (i + e + 2)
      (G e) owner howner hLrho
    · intro h hh hhe
      rw [hcode h hh]
      simpa only [← hhe] using (hreq h hh).1.2.2.1
    · intro h hh hhe
      rw [hcode h hh]
      change GoodLevel (T e) (i + e + 2)
        (length (restrict (seqAt K c h) (mUnpair2 (seqAt W d h))))
      rw [length_restrict hI0]
      simpa only [← hhe] using (hreq h hh).2
    · intro l _hl
      exact exists_levelMask_of_delta0 (ModelsOracleISigma.zero hI) hT e l
    · exact hGs e he
  have hsub : MaskSubset (exp2 L) A (G e) := by
    intro w hw hAw
    obtain ⟨h, hh, hhe, hp⟩ := (hA.2 w hw).mp hAw
    apply ((hGs e he).2 w hw).mpr
    refine ⟨⟨h, hh, hhe, ?_⟩, ?_⟩
    · rw [hcode h hh]
      exact (restrict_prefix hI0 (hreq h hh).1.1 (hreq h hh).1.2.1).trans hp
    · intro hTw
      have hn : ¬ T e (seqAt K c h) := by
        simpa only [← hhe] using (hreq h hh).1.2.2.2
      exact hn ((htree e _ hTw).2 _ hp)
  have hexponent : i + 1 + e + 1 = i + e + 2 := by ring
  rw [hexponent]
  exact (mul_le_mul_of_nonneg_left (hsub.card_le hI0) zero_le).trans hbudget

theorem exists_treeEscapeTest (hI : ModelsOracleISigma 1 M Z)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1)))
    (htree : ∀ e : M, IsTree (T e)) :
    ∃ p : M, Randomness.Test p Z ∧ ∀ i σ w : M,
      Randomness.Cert p Z i σ w ↔ TreeEscapeRequest T i σ w := by
  obtain ⟨p, hp⟩ := exists_treeEscapeProgram hI hT
  refine ⟨p, ?_, hp⟩
  intro i K c W d k hlist _hw hcert
  exact treeEscape_kraft hI hT htree i K c W d k hlist
    (fun h hh ↦ (hp i _ _).mp (hcert h hh))

end Pigeonhole_Principle.BinaryTree
