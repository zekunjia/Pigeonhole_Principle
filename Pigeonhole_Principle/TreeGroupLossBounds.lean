module

public import Pigeonhole_Principle.TreeLevelCounting
public import Pigeonhole_Principle.GroupedCylinderBounds

@[expose] public section

namespace Pigeonhole_Principle.BinaryTree

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

def IsGroupLossMask (T : M → Prop) (K c k L : M) (owner : M → M) (e A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ u < exp2 L,
    bitM A u = 1 ↔ (∃ h < k, owner h = e ∧ Prefix (seqAt K c h) (mk L u)) ∧ ¬ T (mk L u)

theorem IsTree.exists_prefix_value (hI0 : ModelsISigma 0 M ∅)
    {T : M → Prop} (hT : IsTree T) {σ l : M} (hσ : T σ) (hl : l ≤ length σ) :
    ∃ v < exp2 l, T (mk l v) ∧ Prefix (mk l v) σ := by
  let τ := restrict σ l
  have hp : Prefix τ σ := restrict_prefix hI0 (hT σ hσ).1 hl
  have hv : value τ < exp2 l := by
    simpa only [τ, Valid, length_restrict hI0] using hp.1
  have heq : mk l (value τ) = τ := by
    simpa only [τ, length_restrict hI0] using mk_length_value hI0 τ
  exact ⟨value τ, hv, heq.symm ▸ (hT σ hσ).2 τ hp, heq.symm ▸ hp⟩

theorem group_loss_budget (hI0 : ModelsISigma 0 M ∅)
    {T : M → Prop} (hT : IsTree T) (K c k L e m A : M) (owner : M → M)
    (howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)))
    (hL : ListLengthBound K c k L)
    (hnodes : ∀ h < k, owner h = e → T (seqAt K c h))
    (hgood : ∀ h < k, owner h = e → GoodLevel T m (length (seqAt K c h)))
    (hlevels : ∀ l ≤ L, ∃ C : M, IsLevelMask T l C)
    (hA : IsGroupLossMask T K c k L owner e A) :
    exp2 m * cardMask (exp2 L) A ≤ exp2 L := by
  classical
  by_cases hnonempty : ∃ h < k, owner h = e
  · have ho : Delta0Function (fun v : Fin 2 → M ↦ owner (v 1)) :=
      (howner.comp ![fun v : Fin 2 → M ↦ v 1]
        (by intro j; fin_cases j; exact .var 1)).congr (fun _ ↦ rfl)
    have hlen : Delta0Function (fun v : Fin 2 → M ↦ length (seqAt K c (v 1))) :=
      .unpairLeft hI0 (.seq hI0 (.const K) (.const c) (.var 1))
    have hP : Delta0Definable (fun v : Fin 1 → M ↦
        ∃ h < k, owner h = e ∧ length (seqAt K c h) = v 0) :=
      (((ho.eq (.const e)).and (hlen.eq (.var 0))).bounded_ex (.const k)).congr (fun _ ↦ Iff.rfl)
    obtain ⟨h, hh, hhe⟩ := hnonempty
    obtain ⟨l, ⟨h₀, hh₀, hh₀e, hh₀l⟩, hmin⟩ :=
      hP.exists_least hI0 ⟨length (seqAt K c h), h, hh, hhe, rfl⟩
    change length (seqAt K c h₀) = l at hh₀l
    have hl : l ≤ L := hh₀l ▸ hL h₀ hh₀
    have hleast (j : M) (hj : j < k) (hje : owner j = e) : l ≤ length (seqAt K c j) := by
      apply le_of_not_gt
      intro hlt
      exact hmin _ hlt ⟨j, hj, hje, rfl⟩
    obtain ⟨C, hC⟩ := hlevels l hl
    obtain ⟨B, hB⟩ := hlevels L le_rfl
    obtain ⟨U, hU⟩ := exists_levelLiftMask hI0 l C L
    obtain ⟨D, hD⟩ := exists_maskDifference hI0 (exp2 L) U B
    have hsub : MaskSubset (exp2 L) A D := by
      intro u hu hAu
      obtain ⟨⟨j, hj, hje, hp⟩, hnot⟩ := (hA.2 u hu).mp hAu
      obtain ⟨v, hv, hTv, hpv⟩ := hT.exists_prefix_value hI0 (hnodes j hj hje) (hleast j hj hje)
      apply (hD.2 u hu).mpr
      refine ⟨(hU.2 u hu).mpr ⟨v, hv, (hC.2 v hv).mpr hTv, hpv.trans hp⟩, ?_⟩
      exact fun hBu ↦ hnot ((hB.2 u hu).mp hBu)
    have hg : GoodLevel T m l := hh₀l ▸ hgood h₀ hh₀ hh₀e
    exact (mul_le_mul_of_nonneg_left (hsub.card_le hI0) zero_le).trans
      (hg.loss_bound hI0 hT hl hC hB hU hD)
  · have hz : cardMask (exp2 L) A = 0 := by
      apply cardMask_eq_zero_of_no_bits hI0
      intro u hu hAu
      obtain ⟨⟨h, hh, he, _hp⟩, _hn⟩ := (hA.2 u hu).mp hAu
      exact hnonempty ⟨h, hh, he⟩
    rw [hz, mul_zero]
    exact zero_le

end Pigeonhole_Principle.BinaryTree
