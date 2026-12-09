module

public import Pigeonhole_Principle.ThinningEqualityTables
public import Pigeonhole_Principle.ThinningPatternPadding
public import Pigeonhole_Principle.CodedRamseyInMasks

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

theorem patternHomogeneous_of_four_tables
    (G : Fin 3 → (Fin 3 → M) → M) (k : M) {Y Z : Set M}
    (C : (Fin 4 → M) → M)
    (htable : ∀ v w, C v = C w → ∀ ℓ < k, ∀ m < k,
      ∀ c c' : Fin 3, ∀ i j p q : Fin 4,
        (G c ![ℓ, v i, v j] = G c' ![m, v p, v q] ↔
          G c ![ℓ, w i, w j] = G c' ![m, w p, w q]))
    (hcolor : ∀ v w : Fin 4 → M, StrictMono v → StrictMono w →
      (∀ i, v i ∈ Z) → (∀ i, w i ∈ Z) → C v = C w)
    (hYZ : Y ⊆ Z) {z₀ z₁ : M} (hz₀ : z₀ ∈ Z) (hz₁ : z₁ ∈ Z)
    (hz : z₀ < z₁) (hyz : ∀ x ∈ Y, x < z₀) :
    PatternHomogeneous (component (boundedComponentFamily G k)) Y := by
  intro α β s r s' r' hs hr hs' hr' hpattern
  obtain ⟨v, w, hv, hw, hvZ, hwZ, κ, hvκ, hwκ⟩ :=
    exists_joint_four_tuple hYZ hz₀ hz₁ hz hyz hs hr hs' hr' hpattern
  have he := htable v w (hcolor v w hv hw hvZ hwZ)
    α.1.val α.1.property β.1.val β.1.property α.2 β.2 (κ 0) (κ 1) (κ 2) (κ 3)
  simpa [hvκ, hwκ, points, component, boundedComponentFamily] using he

theorem CodedHomogeneousSequence.color_of_image {r : ℕ} {F : (Fin r → M) → M}
    {B n c i : M} (h : Pigeonhole_Principle.CodedHomogeneousSequence r F B n c i)
    (v : Fin r → M) (hv : StrictMono v)
    (himage : ∀ j, ∃ q < n, seqAt B c q = v j) : F v = i := by
  classical
  choose q hq he using himage
  have hmono : StrictMono q := by
    intro j l hjl
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.mp hn) with hlt | heq
    · have hc := h.2.2.1 _ _ hlt (hq j)
      rw [he j, he l] at hc
      exact (not_lt_of_ge (hv hjl).le hc)
    · have hc : v j = v l := (he j).symm.trans (congrArg (seqAt B c) heq.symm |>.trans (he l))
      exact (hv hjl).ne hc
  have hc := h.2.2.2 q hmono hq
  have heq : (fun j ↦ seqAt B c (q j)) = v := funext he
  rwa [heq] at hc

end Pigeonhole_Principle.Thinning
