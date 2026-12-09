module

public import Pigeonhole_Principle.TreeGroupLossBounds

@[expose] public section

namespace Pigeonhole_Principle.BinaryTree

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

theorem exists_groupLossMasks (hI0 : ModelsISigma 0 M ∅)
    (K c k L E : M) (owner : M → M)
    (howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)))
    (T : M → M → Prop) (J : M → M)
    (hJ : Delta0Function (fun v : Fin 1 → M ↦ J (v 0)))
    (hlevel : ∀ e < E, IsLevelMask (T e) L (J e)) :
    ∃ G : M → M, Delta0Function (fun v : Fin 1 → M ↦ G (v 0)) ∧
      ∀ e < E, IsGroupLossMask (T e) K c k L owner e (G e) := by
  obtain ⟨C, hC, hCs⟩ := exists_groupCoverMask_family hI0 K c k L owner howner
  have hC0 : Delta0Function (fun v : Fin 2 → M ↦ C (v 0)) :=
    (hC.comp ![fun v : Fin 2 → M ↦ v 0]
      (by intro j; fin_cases j; exact .var 0)).congr (fun _ ↦ rfl)
  have hJ0 : Delta0Function (fun v : Fin 2 → M ↦ J (v 0)) :=
    (hJ.comp ![fun v : Fin 2 → M ↦ v 0]
      (by intro j; fin_cases j; exact .var 0)).congr (fun _ ↦ rfl)
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      bitM (C (v 0)) (v 1) = 1 ∧ bitM (J (v 0)) (v 1) ≠ 1) :=
    ((Delta0Function.bit hI0 hC0 (.var 1)).eq (.const 1)).and
      (((Delta0Function.bit hI0 hJ0 (.var 1)).eq (.const 1)).not)
  obtain ⟨G, hG, hGb, hGs⟩ := hp.exists_bitmask_function hI0 (exp2 L)
  refine ⟨fun e ↦ G ![e], hG.congr (fun v ↦ congrArg G (by ext j; fin_cases j; rfl)), ?_⟩
  intro e he
  refine ⟨hGb ![e], fun u hu ↦ ?_⟩
  have hg : bitM (G ![e]) u = 1 ↔ bitM (C e) u = 1 ∧ bitM (J e) u ≠ 1 := by
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hGs ![e] u hu
  exact hg.trans (and_congr ((hCs e).2 u hu) (not_congr ((hlevel e he).2 u hu)))

theorem exists_groupLoss_union_sum (hI0 : ModelsISigma 0 M ∅)
    (K c k L E : M) (owner : M → M) (T : M → M → Prop)
    (hlist : IsPrefixFreeList K c k) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGs : ∀ e < E, IsGroupLossMask (T e) K c k L owner e (G e)) :
    ∃ D < exp2 (exp2 L),
      (∀ u < exp2 L, bitM D u = 1 ↔ ∃ e < E, bitM (G e) u = 1) ∧
      ∃ F : M → M, Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) ∧
        IsInternalSum E (fun e ↦ cardMask (exp2 L) (G e)) F ∧ F E = cardMask (exp2 L) D := by
  have hG1 : Delta0Function (fun v : Fin 2 → M ↦ G (v 1)) :=
    (hG.comp ![fun v : Fin 2 → M ↦ v 1]
      (by intro j; fin_cases j; exact .var 1)).congr (fun _ ↦ rfl)
  have hp : Delta0Definable (fun v : Fin 2 → M ↦ bitM (G (v 1)) (v 0) = 1) :=
    (Delta0Function.bit hI0 hG1 (.var 0)).eq (.const 1)
  obtain ⟨D, hD, hDs⟩ := (hp.bounded_ex (.const E)).exists_bitmask hI0 (exp2 L)
  have hcover : ∀ u < exp2 L, bitM D u = 1 ↔ ∃ e < E, bitM (G e) u = 1 :=
    hDs
  have hunique : ∀ e < E, ∀ e' < E, ∀ u < exp2 L,
      bitM (G e) u = 1 → bitM (G e') u = 1 → e = e' := by
    intro e he e' he' u hu hGu hGu'
    obtain ⟨⟨j, hj, hje, hpj⟩, _hn⟩ := ((hGs e he).2 u hu).mp hGu
    obtain ⟨⟨j', hj', hje', hpj'⟩, _hn'⟩ := ((hGs e' he').2 u hu).mp hGu'
    have hjj := hlist.unique_cover hj hj' hpj hpj'
    exact hje.symm.trans ((congrArg owner hjj).trans hje')
  obtain ⟨F, hF, hs, heq⟩ := exists_partition_card_sum hI0 (exp2 L) E D G hG hcover hunique
  exact ⟨D, hD, hcover, F, hF, hs, heq⟩

end Pigeonhole_Principle.BinaryTree
