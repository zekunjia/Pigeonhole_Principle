module

public import Pigeonhole_Principle.RandomPositiveTrees
public import Pigeonhole_Principle.RandomBlockSmallness

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem MassTree.exists_leaf_same_projection (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E V : Fin d → M → M}
    {n : Fin d → ℕ} {root : M} {X : Set M} (π : M → M)
    (hN : ∀ j, 0 < N j)
    (hE : ∀ j x z, z < I j → bitM (E j x) z = 1 → π z = π x)
    (h : MassTree d I N S E V n root X) :
    ∃ z ∈ X, π z = π root := by
  induction d generalizing root with
  | zero => exact ⟨root, h, rfl⟩
  | succ d ih =>
    have hc : 0 < cardMask (I 0) (V 0 root) := by
      by_contra hn
      have hz : cardMask (I 0) (V 0 root) = 0 := le_antisymm (not_lt.mp hn) zero_le
      have hh := h.2.1
      rw [hz, mul_zero] at hh
      exact not_le_of_gt (hN 0) hh
    obtain ⟨i, hi, hVi, _⟩ := exists_least_bit hI0 (I 0) (V 0 root) hc
    obtain ⟨z, hz, hπ⟩ := ih (fun j ↦ hN j.succ) (fun j ↦ hE j.succ)
      (h.2.2 i hi hVi).2
    exact ⟨z, hz, hπ.trans (hE 0 root i hi (h.2.2 i hi hVi).1)⟩

theorem not_positiveTree_of_dyadic_projection (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {F : M → M} {root c D C : M} {X : Set M}
    (hc : ∀ n : ℕ, (n : M) < c) (hD : 0 < D) (hN : ∀ j, 0 < N j)
    (π : M → M) (hπ : ∀ z < D, π z = z)
    (hE : ∀ j x z, z < I j → bitM (E j x) z = 1 → π z = π x)
    (hX : ∀ z ∈ X, bitM C (π z) = 1)
    (hsmall : exp2 c * cardMask D C ≤ D) :
    ¬ PositiveTree (d + 1) (Fin.cons D I) (Fin.cons D N)
      (Fin.cons (c + 1) S) (Fin.cons F E) root X := by
  rintro ⟨n, V, _hV, ht⟩
  have hsub : MaskSubset D (V 0 root) C := by
    intro z hz hVz
    have htail : MassTree d I N S E (fun j ↦ V j.succ) (fun j ↦ n j.succ) z X :=
      (ht.2.2 z hz hVz).2
    obtain ⟨x, hx, he⟩ := htail.exists_leaf_same_projection hI0 π hN hE
    simpa only [he, hπ z hz] using hX x hx
  apply not_polynomialMass_of_dyadic_bound hI0 hc hD hsmall
  refine ⟨n 0, le_trans ht.2.1 ?_⟩
  exact mul_le_mul_of_nonneg_left (hsub.card_le hI0) zero_le

end Pigeonhole_Principle.RandomBlock
