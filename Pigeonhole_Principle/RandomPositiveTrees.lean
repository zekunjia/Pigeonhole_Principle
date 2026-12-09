module

public import Pigeonhole_Principle.RandomBlockColorPruning
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

def MassTree : (d : ℕ) → (Fin d → M) → (Fin d → M) → (Fin d → M) →
    (Fin d → M → M) → (Fin d → M → M) → (Fin d → ℕ) → M → Set M → Prop
  | 0, _, _, _, _, _, _, x, X => x ∈ X
  | d + 1, I, N, S, E, V, n, x, X =>
      V 0 x < exp2 (I 0) ∧ N 0 ≤ S 0 ^ n 0 * cardMask (I 0) (V 0 x) ∧
      ∀ i < I 0, bitM (V 0 x) i = 1 → bitM (E 0 x) i = 1 ∧
        MassTree d (fun j ↦ I j.succ) (fun j ↦ N j.succ) (fun j ↦ S j.succ)
          (fun j ↦ E j.succ) (fun j ↦ V j.succ) (fun j ↦ n j.succ) i X

def PositiveTree (d : ℕ) (I N S : Fin d → M) (E : Fin d → M → M)
    (root : M) (X : Set M) : Prop :=
  ∃ n : Fin d → ℕ, ∃ V : Fin d → M → M,
    (∀ j, Delta0Function (fun v : Fin 1 → M ↦ V j (v 0))) ∧
    MassTree d I N S E V n root X

theorem MassTree.mono {d : ℕ} {I N S : Fin d → M} {E V : Fin d → M → M}
    {n : Fin d → ℕ} {x : M} {X Y : Set M}
    (h : MassTree d I N S E V n x X) (hXY : X ⊆ Y) :
    MassTree d I N S E V n x Y := by
  induction d generalizing x with
  | zero => exact hXY h
  | succ d ih =>
    exact ⟨h.1, h.2.1, fun i hi hv ↦ ⟨(h.2.2 i hi hv).1,
      ih (h.2.2 i hi hv).2⟩⟩

theorem PositiveTree.mono {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root : M} {X Y : Set M} (h : PositiveTree d I N S E root X) (hXY : X ⊆ Y) :
    PositiveTree d I N S E root Y := by
  obtain ⟨n, V, hV, ht⟩ := h
  exact ⟨n, V, hV, ht.mono hXY⟩

theorem MassTree.exists_leaf (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E V : Fin d → M → M}
    {n : Fin d → ℕ} {root : M} {X : Set M} (hN : ∀ j, 0 < N j)
    (h : MassTree d I N S E V n root X) : X.Nonempty := by
  induction d generalizing root with
  | zero => exact ⟨root, h⟩
  | succ d ih =>
    have hc : 0 < cardMask (I 0) (V 0 root) := by
      by_contra hn
      have he : cardMask (I 0) (V 0 root) = 0 := le_antisymm (not_lt.mp hn) zero_le
      have hh := h.2.1
      rw [he, mul_zero] at hh
      exact not_le_of_gt (hN 0) hh
    obtain ⟨i, hi, hv, _⟩ := exists_least_bit hI0 (I 0) (V 0 root) hc
    exact ih (fun j ↦ hN j.succ) (h.2.2 i hi hv).2

theorem PositiveTree.nonempty (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root : M} {X : Set M} (hN : ∀ j, 0 < N j)
    (h : PositiveTree d I N S E root X) : X.Nonempty := by
  obtain ⟨_n, _V, _hV, ht⟩ := h
  exact ht.exists_leaf hI0 hN

theorem MassTree.full {d : ℕ} (I N S : Fin d → M) (E : Fin d → M → M)
    (hEb : ∀ j x, E j x < exp2 (I j))
    (hEc : ∀ j x, N j ≤ cardMask (I j) (E j x)) (root : M) :
    MassTree d I N S E E (fun _ ↦ 0) root Set.univ := by
  induction d generalizing root with
  | zero => exact Set.mem_univ root
  | succ d ih =>
    refine ⟨hEb 0 root, by simpa only [pow_zero, one_mul] using hEc 0 root, ?_⟩
    intro i _hi hEi
    exact ⟨hEi, ih (fun j ↦ I j.succ) (fun j ↦ N j.succ) (fun j ↦ S j.succ)
      (fun j ↦ E j.succ) (fun j x ↦ hEb j.succ x) (fun j x ↦ hEc j.succ x) i⟩

theorem positiveTree_univ {d : ℕ} (I N S : Fin d → M) (E : Fin d → M → M)
    (hE : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ E j (v 0)))
    (hEb : ∀ j x, E j x < exp2 (I j))
    (hEc : ∀ j x, N j ≤ cardMask (I j) (E j x)) (root : M) :
    PositiveTree d I N S E root Set.univ :=
  ⟨fun _ ↦ 0, E, hE, MassTree.full I N S E hEb hEc root⟩

theorem MassTree.color_prune {d : ℕ} {I N S : Fin d → M}
    {E V P : Fin d → M → M} {n : Fin d → ℕ} {root k a : M}
    {G : M → M} {X : Set M} (hS : ∀ j, k ≤ S j)
    (h : MassTree d I N S E V n root X) (hp : PrunesColor k d I V P root a G) :
    MassTree d I N S E P (fun j ↦ n j + 1) root {x | x ∈ X ∧ G x = a} := by
  induction d generalizing root with
  | zero => exact ⟨h, hp⟩
  | succ d ih =>
    refine ⟨hp.1, polynomial_mass_after_factor (hS 0) hp.2.1 h.2.1, ?_⟩
    intro i hi hPi
    obtain ⟨hVi, hpi⟩ := hp.2.2 i hi hPi
    exact ⟨(h.2.2 i hi hVi).1, ih (fun j ↦ hS j.succ) (h.2.2 i hi hVi).2 hpi⟩

theorem PositiveTree.union (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root : M} {X Y : Set M} (hS : ∀ j, 2 ≤ S j)
    (hX : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ∈ X))
    (h : PositiveTree d I N S E root (X ∪ Y)) :
    PositiveTree d I N S E root X ∨ PositiveTree d I N S E root Y := by
  classical
  obtain ⟨n, V, hV, ht⟩ := h
  let G : M → M := fun x ↦ if x ∈ X then 0 else 1
  have hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)) :=
    Delta0Function.ite hX (.const 0) (.const 1)
  have hGb (x : M) : G x < 2 := by
    dsimp only [G]
    split_ifs
    · exact ExpArith.two_pos
    · exact one_lt_two
  obtain ⟨f, P, _hf, hP, hprune⟩ := exists_color_pruned_tree_family hI0 d I V hV 2
    ExpArith.two_pos G hG hGb
  have hp : PositiveTree d I N S E root {x | x ∈ X ∪ Y ∧ G x = f root} :=
    ⟨fun j ↦ n j + 1, P, hP, ht.color_prune hS (hprune root).2⟩
  by_cases ha : f root = 0
  · left
    apply hp.mono
    intro x hx
    by_contra hnx
    have hGx : G x = 1 := ite_eq_right hnx
    exact one_ne_zero (hGx.symm.trans (hx.2.trans ha))
  · right
    apply hp.mono
    intro x hx
    rcases hx.1 with hxx | hxy
    · have hGx : G x = 0 := ite_eq_left hxx
      exact (ha (hx.2.symm.trans hGx)).elim
    · exact hxy

theorem not_positiveTree_empty (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root : M} (hN : ∀ j, 0 < N j) : ¬ PositiveTree d I N S E root ∅ := by
  intro h
  exact Set.not_nonempty_empty (h.nonempty hI0 hN)

theorem nonpositiveTree_union (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root : M} {X Y : Set M} (hS : ∀ j, 2 ≤ S j)
    (hX : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ∈ X))
    (hx : ¬ PositiveTree d I N S E root X) (hy : ¬ PositiveTree d I N S E root Y) :
    ¬ PositiveTree d I N S E root (X ∪ Y) := by
  intro h
  exact (h.union hI0 hS hX).elim hx hy

end Pigeonhole_Principle.RandomBlock
