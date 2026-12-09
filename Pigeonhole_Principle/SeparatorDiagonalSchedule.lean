module

public import Init

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

universe u

def Increment {M : Type u} (F : Nat → Nat → M → M → Prop)
    (r : Nat) : Nat → M → M → Prop
  | 0 => F r 0
  | n+1 => fun x y => F r (n+1) x y ∧ ¬ F r n x y

theorem exists_increment {M : Type u} {F : Nat → Nat → M → M → Prop}
    {r n : Nat} {x y : M} (h : F r n x y) : ∃ k, k ≤ n ∧ Increment F r k x y := by
  classical
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, h⟩
  | succ n ih =>
    by_cases old : F r n x y
    · obtain ⟨k, hk, hinc⟩ := ih old
      exact ⟨k, Nat.le.step hk, hinc⟩
    · exact ⟨n+1, Nat.le_refl _, h, old⟩

theorem Increment.mem {M : Type u} {F : Nat → Nat → M → M → Prop}
    {r n : Nat} {x y : M} (h : Increment F r n x y) : F r n x y := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem occurs_iff {M : Type u} (scale : Nat → M) (F : Nat → Nat → M → M → Prop)
    (listed : Nat → M → M → M → Prop)
    (fresh : ∀ j x y, ¬listed 0 j x y)
    (append : ∀ s j x y, listed (s+1) j x y ↔ listed s j x y ∨
      ∃ r n, r+n = s ∧ j = scale r ∧ Increment F r n x y)
    (j x y : M) :
    (∃ s, listed s j x y) ↔ ∃ r n, j = scale r ∧ F r n x y := by
  constructor
  · rintro ⟨s, hs⟩
    induction s with
    | zero => exact False.elim (fresh j x y hs)
    | succ s ih =>
      rcases (append s j x y).mp hs with old | ⟨r,n,_,hj,h⟩
      · exact ih old
      · exact ⟨r,n,hj,h.mem⟩
  · rintro ⟨r,n,hj,h⟩
    obtain ⟨k, _, hk⟩ := exists_increment h
    exact ⟨r+k+1, (append (r+k) j x y).mpr (.inr ⟨r,k,rfl,hj,hk⟩)⟩

end Pigeonhole_Principle.SeparatorDiagonal
