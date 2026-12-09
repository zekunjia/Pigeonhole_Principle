module

public import Pigeonhole_Principle.TreeLossCoding
public import Pigeonhole_Principle.OracleTreeLevelRows
public import Pigeonhole_Principle.SparseRequirements

@[expose] public section

namespace Pigeonhole_Principle.BinaryTree

open ExpArith BinaryString

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem level_density_bound_mono (hI0 : ModelsISigma 0 M ∅)
    {T : M → Prop} (hT : IsTree T) {l L A B i : M} (hl : l ≤ L)
    (hA : IsLevelMask T l A) (hB : IsLevelMask T L B)
    (hb : exp2 i * cardMask (exp2 l) A ≤ exp2 l) :
    exp2 i * cardMask (exp2 L) B ≤ exp2 L := by
  have hm := level_density_mono hI0 hT hl hA hB
  apply (mul_le_mul_iff_right₀ (exp2_pos l)).mp
  calc
    exp2 l * (exp2 i * cardMask (exp2 L) B) =
        exp2 i * (exp2 l * cardMask (exp2 L) B) := by ring
    _ ≤ exp2 i * (exp2 L * cardMask (exp2 l) A) := mul_le_mul_of_nonneg_left hm zero_le
    _ = exp2 L * (exp2 i * cardMask (exp2 l) A) := by ring
    _ ≤ exp2 L * exp2 l := mul_le_mul_of_nonneg_left hb zero_le
    _ = exp2 l * exp2 L := mul_comm _ _

theorem tree_certificate_kraft (hI : ModelsOracleISigma 1 M Z)
    {T : M → M → Prop}
    (hT : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ T (v 0) (v 1)))
    (i K c k E : M) (owner : M → M)
    (howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)))
    (hlist : IsPrefixFreeList K c k) (hE : ∀ h < k, owner h < E)
    (htree : ∀ d : M, IsTree (T d))
    (hmono : ∀ d d' : M, d ≤ d' → ∀ σ : M, T d σ → T d' σ)
    (hsource : ∀ d : M, ∃ L A : M, IsLevelMask (T d) L A ∧
      exp2 (i + 1) * cardMask (exp2 L) A ≤ exp2 L)
    (hnodes : ∀ h < k, T (owner h) (seqAt K c h))
    (hgood : ∀ h < k, GoodLevel (T (owner h)) (i + 3 + owner h) (length (seqAt K c h))) :
    KraftBound i K c k := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨L₀, B₀, hB₀, hb₀⟩ := hsource E
  let L := L₀ + exp2 K
  have hL₀ : L₀ ≤ L := le_self_add
  have hL : ListLengthBound K c k L := by
    intro h _hh
    exact ((mUnpair1_le hI0 _).trans (seqAt_lt hI0 K c h).le).trans le_add_self
  obtain ⟨J, hJ, hJs⟩ := exists_sigma_tree_level_rows hI hT (E + 1) L
  have hJE : IsLevelMask (T E) L (J E) := hJs E (ExpArith.lt_add_one E)
  have hsmall : exp2 (i + 1) * cardMask (exp2 L) (J E) ≤ exp2 L :=
    level_density_bound_mono hI0 (htree E) hL₀ hB₀ hJE hb₀
  obtain ⟨G, hG, hGs⟩ := exists_groupLossMasks hI0 K c k L E owner howner T J hJ
    (fun e he ↦ hJs e (he.trans (ExpArith.lt_add_one E)))
  obtain ⟨D, _hD, hDcover, F, hF, hsF, heqF⟩ :=
    exists_groupLoss_union_sum hI0 K c k L E owner T hlist G hG hGs
  have hgroup (e : M) (he : e < E) :
      exp2 (i + 3 + e) * cardMask (exp2 L) (G e) ≤ exp2 L := by
    apply group_loss_budget hI0 (htree e) K c k L e (i + 3 + e) (G e) owner howner hL
    · intro h hh hhe
      simpa only [hhe] using hnodes h hh
    · intro h hh hhe
      simpa only [hhe] using hgood h hh
    · intro l _hl
      obtain ⟨J', _hJ', hJ's⟩ := exists_sigma_tree_level_rows hI hT (e + 1) l
      exact ⟨J' e, hJ's e (ExpArith.lt_add_one e)⟩
    · exact hGs e he
  have hloss : exp2 (i + 1) * cardMask (exp2 L) D ≤ exp2 L := by
    rw [← heqF]
    apply internal_dyadic_geometric_bound hI0 hF hsF
    intro e he
    have hle : i + 1 + e + 1 ≤ i + 3 + e := by
      calc i + 1 + e + 1 = i + e + 2 := by ring
           _ ≤ i + e + 3 := add_le_add_right (by norm_num : (2 : M) ≤ 3) _
           _ = i + 3 + e := by ring
    exact (mul_le_mul_of_nonneg_right (exp2_mono hle) zero_le).trans (hgroup e he)
  obtain ⟨A, hA⟩ := exists_listCoverMask hI0 K c k L
  apply (kraftBound_iff_at_level hI0 hlist hL hA).mpr
  have hcover : ∀ u < exp2 L, bitM A u = 1 → bitM (J E) u = 1 ∨ bitM D u = 1 := by
    intro u hu hAu
    obtain ⟨h, hh, hp⟩ := (hA.2 u hu).mp hAu
    by_cases ht : T (owner h) (mk L u)
    · exact Or.inl ((hJE.2 u hu).mpr (hmono (owner h) E (hE h hh).le _ ht))
    · apply Or.inr
      apply (hDcover u hu).mpr
      exact ⟨owner h, hE h hh, ((hGs (owner h) (hE h hh)).2 u hu).mpr
        ⟨⟨h, hh, rfl, hp⟩, ht⟩⟩
  have hc := cardMask_le_add_of_cover hI0 (exp2 L) A (J E) D hcover
  have hboth : exp2 (i + 1) * (cardMask (exp2 L) (J E) + cardMask (exp2 L) D) ≤
      2 * exp2 L := by
    simpa only [mul_add, two_mul] using add_le_add hsmall hloss
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : M) < 2)).mp
  calc
    2 * (exp2 i * cardMask (exp2 L) A) = exp2 (i + 1) * cardMask (exp2 L) A := by
      rw [exp2_succ_eq_two_mul]
      ring
    _ ≤ exp2 (i + 1) * (cardMask (exp2 L) (J E) + cardMask (exp2 L) D) :=
      mul_le_mul_of_nonneg_left hc zero_le
    _ ≤ 2 * exp2 L := hboth

end Pigeonhole_Principle.BinaryTree
