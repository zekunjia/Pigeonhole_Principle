module

public import Pigeonhole_Principle.RandomPositiveTrees

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem MassTree.avoiding_prune {d : ℕ} {I N S : Fin d → M}
    {E V P : Fin d → M → M} {n : Fin d → ℕ} {root l : M}
    {G : M → M} {X : Set M} (hS : ∀ j, 2 ≤ S j)
    (h : MassTree d I N S E V n root X) (hp : PrunesAvoiding d I V P root l G) :
    MassTree d I N S E P (fun j ↦ n j + 1) root
      {x | x ∈ X ∧ bitM (G x) l ≠ 1} := by
  induction d generalizing root with
  | zero => exact ⟨h, hp⟩
  | succ d ih =>
    refine ⟨hp.1, polynomial_mass_after_factor (hS 0) hp.2.1 h.2.1, ?_⟩
    intro i hi hPi
    obtain ⟨hVi, hpi⟩ := hp.2.2 i hi hPi
    exact ⟨(h.2.2 i hi hVi).1, ih (fun j ↦ hS j.succ) (h.2.2 i hi hVi).2 hpi⟩

theorem PositiveTree.exists_avoiding_label (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root : M} {X : Set M} (hS : ∀ j, 2 ≤ S j)
    (h : PositiveTree d I N S E root X) (L m : M) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGb : ∀ x, cardMask L (G x) ≤ m) (hsmall : (2 : M) ^ d * m < L) :
    ∃ l < L, PositiveTree d I N S E root {x | x ∈ X ∧ bitM (G x) l ≠ 1} := by
  obtain ⟨n, V, hV, ht⟩ := h
  obtain ⟨l, hl, P, hP, hp⟩ :=
    exists_pruned_tree_avoiding_label hI0 d I V hV L m root G hG hGb hsmall
  exact ⟨l, hl, fun j ↦ n j + 1, P, hP, ht.avoiding_prune hS hp⟩

theorem PositiveTree.exists_monochromatic (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root k : M} {X : Set M} (hk : 0 < k) (hS : ∀ j, k ≤ S j)
    (h : PositiveTree d I N S E root X) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0))) (hGb : ∀ x, G x < k) :
    ∃ a < k, PositiveTree d I N S E root {x | x ∈ X ∧ G x = a} := by
  obtain ⟨n, V, hV, ht⟩ := h
  obtain ⟨f, P, _hf, hP, hp⟩ :=
    exists_color_pruned_tree_family hI0 d I V hV k hk G hG hGb
  exact ⟨f root, (hp root).1, fun j ↦ n j + 1, P, hP,
    ht.color_prune hS (hp root).2⟩

theorem PositiveTree.exists_avoiding_mask (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root B X : M} (hS : ∀ j, 2 ≤ S j)
    (h : PositiveTree d I N S E root {x | x < B ∧ bitM X x = 1})
    (L m : M) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGb : ∀ x, cardMask L (G x) ≤ m) (hsmall : (2 : M) ^ d * m < L) :
    ∃ l < L, ∃ Y < exp2 B,
      MaskSubset B Y X ∧
      PositiveTree d I N S E root {x | x < B ∧ bitM Y x = 1} ∧
      ∀ x < B, bitM Y x = 1 ↔ bitM X x = 1 ∧ bitM (G x) l ≠ 1 := by
  obtain ⟨l, hl, hp⟩ := h.exists_avoiding_label hI0 hS L m G hG hGb hsmall
  have hpred : Delta0Definable (fun v : Fin 1 → M ↦
      bitM X (v 0) = 1 ∧ bitM (G (v 0)) l ≠ 1) :=
    ((Delta0Function.bit hI0 (.const X) (.var 0)).eq (.const 1)).and
      (((Delta0Function.bit hI0 hG (.const l)).eq (.const 1)).not)
  obtain ⟨Y, hY, hYs⟩ := hpred.exists_bitmask hI0 B
  refine ⟨l, hl, Y, hY, fun x hx hYx ↦ ((hYs x hx).mp hYx).1, ?_, hYs⟩
  apply hp.mono
  intro x hx
  exact ⟨hx.1.1, (hYs x hx.1.1).mpr ⟨hx.1.2, hx.2⟩⟩

end Pigeonhole_Principle.RandomBlock
