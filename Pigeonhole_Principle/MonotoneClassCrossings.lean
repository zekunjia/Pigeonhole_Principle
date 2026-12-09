module

public import Pigeonhole_Principle.PartitionClassRanks

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem coded_rank_crossings_le (hI0 : ModelsISigma 0 M ∅)
    (R q K t g D : M)
    (hstep : ∀ j < g,
      seqAt R q (seqAt K t j) + bitM D j ≤ seqAt R q (seqAt K t (j + 1))) :
    cardMask g D ≤ seqAt R q (seqAt K t g) := by
  have hrank : Delta0Function (fun v : Fin 1 → M ↦ seqAt R q (seqAt K t (v 0))) :=
    Delta0Function.seq hI0 (.const R) (.const q)
      (Delta0Function.seq hI0 (.const K) (.const t) (.var 0))
  have hdef : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ≤ g →
      cardMask (v 0) D ≤ seqAt R q (seqAt K t (v 0))) :=
    ((Delta0Function.var 0).le (.const g)).imp
      ((Delta0Function.card hI0 (.var 0) (.const D)).le hrank)
  have hz : cardMask 0 D = 0 := le_antisymm (cardMask_le hI0 0 D) zero_le
  refine hdef.induction hI0 (by
    simp only [Matrix.cons_val_zero, hz]
    intro _
    exact zero_le) (fun j hj hjg ↦ ?_) g le_rfl
  simp only [Matrix.cons_val_zero] at hj hjg ⊢
  have hjlt : j < g := add_one_le_iff.mp hjg
  rw [cardMask_succ hI0]
  exact le_trans (add_le_add (hj hjlt.le) le_rfl) (hstep j hjlt)

theorem coded_class_crossings_lt (hI0 : ModelsISigma 0 M ∅)
    {s : M} {E P : M → M → Prop} (hO : BoundedClassOrder s E P)
    (hE : Delta0Definable (fun v : Fin 2 → M ↦ E (v 0) (v 1)))
    (hP : Delta0Definable (fun v : Fin 2 → M ↦ P (v 0) (v 1)))
    {A : M} (hA : IsClassRepresentatives s E A)
    (K t g : M)
    (hbound : ∀ j ≤ g, seqAt K t j < s)
    (hstep : ∀ j < g,
      E (seqAt K t j) (seqAt K t (j + 1)) ∨
        P (seqAt K t j) (seqAt K t (j + 1))) :
    ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔ ¬ E (seqAt K t j) (seqAt K t (j + 1))) ∧
      cardMask g D < cardMask s A := by
  have ht0 : Delta0Function (fun v : Fin 1 → M ↦ seqAt K t (v 0)) :=
    Delta0Function.seq hI0 (.const K) (.const t) (.var 0)
  have ht1 : Delta0Function (fun v : Fin 1 → M ↦ seqAt K t (v 0 + 1)) :=
    Delta0Function.seq hI0 (.const K) (.const t)
      ((Delta0Function.var 0).add (.const 1))
  have hCross : Delta0Definable (fun v : Fin 1 → M ↦
      ¬ E (seqAt K t (v 0)) (seqAt K t (v 0 + 1))) :=
    (hE.comp ![(fun v ↦ seqAt K t (v 0)), (fun v ↦ seqAt K t (v 0 + 1))]
      (by intro i; fin_cases i; exact ht0; exact ht1)).not
  obtain ⟨D, hD, hDs⟩ := hCross.exists_bitmask hI0 g
  obtain ⟨q, _hq, hqbound, hqeq, hqlt⟩ := exists_class_rank hI0 hO hE hP hA
  have hcount : cardMask g D ≤ seqAt s q (seqAt K t g) := by
    apply coded_rank_crossings_le hI0 s q K t g D
    intro j hj
    have hj0 := hbound j hj.le
    have hj1 := hbound (j + 1) (add_one_le_iff.mpr hj)
    rcases hstep j hj with heq | hlt
    · have hz : bitM D j = 0 := by
        rcases bitM_eq_zero_or_one hI0 D j with h0 | h1
        · exact h0
        · exact ((hDs j hj).mp h1 heq).elim
      rw [hz, add_zero, hqeq _ hj0 _ hj1 heq]
    · have hlt' := hqlt _ hj0 _ hj1 hlt
      exact le_trans (add_le_add le_rfl (bitM_le_one hI0 D j))
        (add_one_le_iff.mpr hlt')
  exact ⟨D, hD, hDs, lt_of_le_of_lt hcount (hqbound _ (hbound g le_rfl))⟩

theorem coded_class_crossings_le_pred (hI0 : ModelsISigma 0 M ∅)
    {s : M} {E P : M → M → Prop} (hO : BoundedClassOrder s E P)
    (hE : Delta0Definable (fun v : Fin 2 → M ↦ E (v 0) (v 1)))
    (hP : Delta0Definable (fun v : Fin 2 → M ↦ P (v 0) (v 1)))
    {A m : M} (hA : IsClassRepresentatives s E A) (hwidth : cardMask s A ≤ m)
    (K t g : M)
    (hbound : ∀ j ≤ g, seqAt K t j < s)
    (hstep : ∀ j < g,
      E (seqAt K t j) (seqAt K t (j + 1)) ∨
        P (seqAt K t j) (seqAt K t (j + 1))) :
    ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔ ¬ E (seqAt K t j) (seqAt K t (j + 1))) ∧
      cardMask g D + 1 ≤ m := by
  obtain ⟨D, hD, hDs, hlt⟩ := coded_class_crossings_lt hI0 hO hE hP hA K t g hbound hstep
  exact ⟨D, hD, hDs, add_one_le_iff.mpr (lt_of_lt_of_le hlt hwidth)⟩

end Pigeonhole_Principle
