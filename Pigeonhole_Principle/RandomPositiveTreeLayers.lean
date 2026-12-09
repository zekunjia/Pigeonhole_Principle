module

public import Pigeonhole_Principle.RandomPositiveTreeRefinement

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem tail_snoc_vector {α : Type*} {d : ℕ} (v : Fin (d + 1) → α) (a : α) :
    (fun j : Fin (d + 1) ↦ (Fin.snoc v a : Fin (d + 2) → α) j.succ) =
      (Fin.snoc (α := fun _ ↦ α) (fun j : Fin d ↦ v j.succ) a) := by
  ext j
  cases j using Fin.lastCases with
  | last => simp
  | cast j =>
    change (Fin.snoc v a : Fin (d + 2) → α) j.succ.castSucc =
      Fin.snoc (α := fun _ ↦ α) (fun i ↦ v i.succ) a j.castSucc
    simp only [Fin.snoc_castSucc]

theorem MassTree.snoc {d : ℕ} {I N S : Fin d → M}
    {E V : Fin d → M → M} {n : Fin d → ℕ} {root J L T : M}
    {F W : M → M} {m : ℕ} {X Y : Set M}
    (h : MassTree d I N S E V n root X)
    (hstep : ∀ x ∈ X, W x < exp2 J ∧ L ≤ T ^ m * cardMask J (W x) ∧
      ∀ z < J, bitM (W x) z = 1 → bitM (F x) z = 1 ∧ z ∈ Y) :
    MassTree (d + 1) (Fin.snoc I J) (Fin.snoc N L) (Fin.snoc S T)
      (Fin.snoc E F) (Fin.snoc V W) (Fin.snoc n m) root Y := by
  induction d generalizing root with
  | zero => exact hstep root h
  | succ d ih =>
    refine ⟨h.1, h.2.1, fun i hi hVi ↦ ?_⟩
    refine ⟨(h.2.2 i hi hVi).1, ?_⟩
    simpa only [tail_snoc_vector] using ih (h.2.2 i hi hVi).2

theorem PositiveTree.snoc {d : ℕ} {I N S : Fin d → M}
    {E : Fin d → M → M} {root J L T : M} {F W : M → M} {m : ℕ}
    {X Y : Set M} (h : PositiveTree d I N S E root X)
    (hW : Delta0Function (fun v : Fin 1 → M ↦ W (v 0)))
    (hstep : ∀ x ∈ X, W x < exp2 J ∧ L ≤ T ^ m * cardMask J (W x) ∧
      ∀ z < J, bitM (W x) z = 1 → bitM (F x) z = 1 ∧ z ∈ Y) :
    PositiveTree (d + 1) (Fin.snoc I J) (Fin.snoc N L) (Fin.snoc S T)
      (Fin.snoc E F) root Y := by
  obtain ⟨n, V, hV, ht⟩ := h
  refine ⟨Fin.snoc n m, Fin.snoc V W, ?_, ht.snoc hstep⟩
  intro j
  cases j using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hW
  | cast j => simpa only [Fin.snoc_castSucc] using hV j

theorem MassTree.eraseLast (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E V : Fin d → M → M} {n : Fin d → ℕ}
    {root J L T : M} {F W : M → M} {m : ℕ} {X Y : Set M}
    (hL : 0 < L)
    (hstep : ∀ x z, z < J → bitM (F x) z = 1 → z ∈ X → x ∈ Y)
    (h : MassTree (d + 1) (Fin.snoc I J) (Fin.snoc N L) (Fin.snoc S T)
      (Fin.snoc E F) (Fin.snoc V W) (Fin.snoc n m) root X) :
    MassTree d I N S E V n root Y := by
  induction d generalizing root with
  | zero =>
    have hmass : L ≤ T ^ m * cardMask J (W root) := h.2.1
    have hc : 0 < cardMask J (W root) := by
      by_contra hn
      have hz : cardMask J (W root) = 0 := le_antisymm (not_lt.mp hn) zero_le
      rw [hz, mul_zero] at hmass
      exact not_le_of_gt hL hmass
    obtain ⟨z, hz, hWz, _⟩ := exists_least_bit hI0 J (W root) hc
    exact hstep root z hz (h.2.2 z hz hWz).1 (h.2.2 z hz hWz).2
  | succ d ih =>
    refine ⟨h.1, h.2.1, fun i hi hVi ↦ ?_⟩
    refine ⟨(h.2.2 i hi hVi).1, ?_⟩
    apply ih
    simpa only [tail_snoc_vector] using (h.2.2 i hi hVi).2

theorem PositiveTree.eraseLast (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root J L T : M} {F : M → M} {X Y : Set M}
    (hL : 0 < L)
    (hstep : ∀ x z, z < J → bitM (F x) z = 1 → z ∈ X → x ∈ Y)
    (h : PositiveTree (d + 1) (Fin.snoc I J) (Fin.snoc N L) (Fin.snoc S T)
      (Fin.snoc E F) root X) : PositiveTree d I N S E root Y := by
  obtain ⟨n, V, hV, ht⟩ := h
  refine ⟨Fin.init n, Fin.init V, fun j ↦ hV j.castSucc, ?_⟩
  apply MassTree.eraseLast hI0 hL hstep (m := n (Fin.last d)) (W := V (Fin.last d))
  simpa only [Fin.snoc_init_self] using ht

end Pigeonhole_Principle.RandomBlock
