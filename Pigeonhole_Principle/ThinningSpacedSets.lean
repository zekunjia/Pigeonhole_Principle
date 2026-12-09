module

public import Pigeonhole_Principle.CodedThinningTransfer

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*}

section Order

variable [LinearOrder M]

def Spaced (Y Y₀ : Set M) : Prop :=
  Y₀ ⊆ Y ∧
    (∀ a ∈ Y₀, Nonempty (FourIn {x | x ∈ Y ∧ x < a}) ∧
      Nonempty (FourIn {x | x ∈ Y ∧ a < x})) ∧
    (∀ a ∈ Y₀, ∀ b ∈ Y₀, a < b →
      Nonempty (FourIn {x | x ∈ Y ∧ a < x ∧ x < b}))

theorem Spaced.twoSidedRoom {Y Y₀ : Set M} (h : Spaced Y Y₀) :
    HasTwoSidedRoom Y Y₀ := by
  intro b hb
  obtain ⟨⟨L⟩, ⟨U⟩⟩ := h.2.1 b hb
  exact ⟨⟨L.first, L.middle₁, U.first, U.middle₁,
    L.first_lt, L.middle₁_mem.2, U.first_mem.2, U.first_lt,
    L.first_mem.1, L.middle₁_mem.1, h.1 hb, U.first_mem.1, U.middle₁_mem.1⟩⟩

end Order

section Arithmetic

open ExpArith

variable [ExpArith M]

theorem Spaced.rightGaps (hI0 : ModelsISigma 0 M ∅) (B Y : M) {Y₀ : Set M}
    (h : Spaced (maskSet B Y) Y₀) : HasRightGaps (maskSet B Y) Y₀ := by
  intro a ha
  obtain ⟨U⟩ := (h.2.1 a ha).2
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 < B ∧ bitM Y (v 0) = 1 ∧ a < v 0) :=
    ((Delta0Function.var 0).lt (.const B)).and
      (((Delta0Function.bit hI0 (.const Y) (.var 0)).eq (.const 1)).and
        ((Delta0Function.const a).lt (.var 0)))
  obtain ⟨a', ha', hmin⟩ := hp.exists_least hI0
    ⟨U.first, U.first_mem.1.1, U.first_mem.1.2, U.first_mem.2⟩
  refine ⟨a', ⟨ha'.1, ha'.2.1⟩, ha'.2.2, fun b hb hab ↦ ?_⟩
  obtain ⟨V⟩ := h.2.2 a ha b hb hab
  have hle : a' ≤ V.first := by
    by_contra hn
    exact hmin V.first (not_le.mp hn)
      ⟨V.first_mem.1.1, V.first_mem.1.2, V.first_mem.2.1⟩
  exact lt_of_le_of_lt hle V.first_mem.2.2

end Arithmetic

end Pigeonhole_Principle.Thinning
