module

public import Pigeonhole_Principle.RandomPositiveTreeLayers
public import Pigeonhole_Principle.RandomPositiveTreeSmallness

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

def appendLevels {α : Type*} {k : ℕ} :
    {d : ℕ} → (Fin d → α) → (Fin k → α) → Fin (k + d) → α
  | 0, _, w => w
  | d + 1, v, w => Fin.cons (v 0) (appendLevels (fun j : Fin d ↦ v j.succ) w)

theorem appendLevels_property {α : Type*} {P : α → Prop} {d k : ℕ}
    {v : Fin d → α} {w : Fin k → α} (hv : ∀ i, P (v i)) (hw : ∀ j, P (w j)) :
    ∀ j, P (appendLevels v w j) := by
  induction d with
  | zero => exact hw
  | succ d ih =>
    intro j
    cases j using Fin.cases with
    | zero => exact hv 0
    | succ j => exact ih (fun i ↦ hv i.succ) j

theorem MassTree.append {d k : ℕ} {I N S : Fin d → M}
    {E V : Fin d → M → M} {n : Fin d → ℕ}
    {J A T : Fin k → M} {F W : Fin k → M → M} {m : Fin k → ℕ}
    {root : M} {X Y : Set M} (h : MassTree d I N S E V n root X)
    (htail : ∀ x ∈ X, MassTree k J A T F W m x Y) :
    MassTree (k + d) (appendLevels I J) (appendLevels N A) (appendLevels S T)
      (appendLevels E F) (appendLevels V W) (appendLevels n m) root Y := by
  induction d generalizing root with
  | zero => exact htail root h
  | succ d ih =>
    refine ⟨h.1, h.2.1, fun z hz hVz ↦ ?_⟩
    exact ⟨(h.2.2 z hz hVz).1, ih (h.2.2 z hz hVz).2⟩

theorem PositiveTree.append {d k : ℕ} {I N S : Fin d → M}
    {E : Fin d → M → M} {J A T : Fin k → M}
    {F W : Fin k → M → M} {m : Fin k → ℕ} {root : M} {X Y : Set M}
    (h : PositiveTree d I N S E root X)
    (hW : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ W j (v 0)))
    (htail : ∀ x ∈ X, MassTree k J A T F W m x Y) :
    PositiveTree (k + d) (appendLevels I J) (appendLevels N A) (appendLevels S T)
      (appendLevels E F) root Y := by
  obtain ⟨n, V, hV, ht⟩ := h
  exact ⟨appendLevels n m, appendLevels V W,
    appendLevels_property (P := fun f : M → M ↦
      Delta0Function (fun v : Fin 1 → M ↦ f (v 0))) hV hW,
    ht.append htail⟩

theorem MassTree.keep_projection {d : ℕ} {I N S : Fin d → M}
    {E V : Fin d → M → M} {n : Fin d → ℕ} {root : M} {X : Set M}
    (π : M → M)
    (hE : ∀ j x z, z < I j → bitM (E j x) z = 1 → π z = π x)
    (h : MassTree d I N S E V n root X) :
    MassTree d I N S E V n root {z | z ∈ X ∧ π z = π root} := by
  induction d generalizing root with
  | zero => exact ⟨h, rfl⟩
  | succ d ih =>
    refine ⟨h.1, h.2.1, fun z hz hVz ↦ ?_⟩
    have hzE := (h.2.2 z hz hVz).1
    refine ⟨hzE, ?_⟩
    have ht := ih (fun j ↦ hE j.succ) (h.2.2 z hz hVz).2
    exact ht.mono (fun w hw ↦ ⟨hw.1, hw.2.trans (hE 0 root z hz hzE)⟩)

end Pigeonhole_Principle.RandomBlock
