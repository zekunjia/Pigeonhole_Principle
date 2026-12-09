module

public import Pigeonhole_Principle.ThinningAnchorTransport

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M]

def NoThree (D : Set M) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x = y ∨ x = z ∨ y = z

theorem NoThree.exists_two_cover {D : Set M} (h : NoThree D) (fallback : M) :
    ∃ a b : M, a ≤ b ∧ ∀ x ∈ D, x = a ∨ x = b := by
  classical
  by_cases hn : D.Nonempty
  · obtain ⟨a, ha⟩ := hn
    by_cases hb : ∃ b ∈ D, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hb
      have hc : ∀ x ∈ D, x = a ∨ x = b := by
        intro x hx
        rcases h a ha b hb x hx with hab | hax | hbx
        · exact (hba hab.symm).elim
        · exact Or.inl hax.symm
        · exact Or.inr hbx.symm
      rcases le_total a b with hab | hba'
      · exact ⟨a, b, hab, hc⟩
      · exact ⟨b, a, hba', fun x hx ↦ (hc x hx).symm⟩
    · refine ⟨a, a, le_rfl, fun x hx ↦ Or.inl ?_⟩
      by_contra hxa
      exact hb ⟨x, hx, hxa⟩
  · exact ⟨fallback, fallback, le_rfl, fun x hx ↦ (hn ⟨x, hx⟩).elim⟩

def twoPointMap (a p q x : M) : M := if x = a then p else q

theorem twoPointMap_strictMonoOn {D : Set M} {a b p q : M}
    (hab : a ≤ b) (hpq : p < q) (hcover : ∀ x ∈ D, x = a ∨ x = b) :
    StrictMonoOn (twoPointMap a p q) D := by
  intro x hx y hy hxy
  rcases hcover x hx with rfl | rfl <;> rcases hcover y hy with rfl | rfl
  · exact (lt_irrefl _ hxy).elim
  · simpa [twoPointMap, ne_of_gt hxy] using hpq
  · exact (not_lt_of_ge hab hxy).elim
  · exact (lt_irrefl _ hxy).elim

theorem twoPointMap_inverse {D : Set M} {a b p q : M}
    (hpq : p < q) (hcover : ∀ x ∈ D, x = a ∨ x = b) :
    ∀ x ∈ D, twoPointMap p a b (twoPointMap a p q x) = x := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    simp [twoPointMap]
  · have hxb := (hcover x hx).resolve_left hxa
    simp only [twoPointMap, ite_eq_right hxa, ite_eq_right hpq.ne']
    exact hxb.symm

def twoAnchorMotion {Y₀ D : Set M} (a b p q : M)
    (hab : a ≤ b) (hpq : p < q) (hp : p ∈ Y₀) (hq : q ∈ Y₀)
    (hcover : ∀ x ∈ D, x = a ∨ x = b) : AnchorMotion Y₀ D where
  forward := twoPointMap a p q
  backward := twoPointMap p a b
  forward_mono := twoPointMap_strictMonoOn hab hpq hcover
  backward_mono := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [twoPointMap_inverse hpq hcover x hx, twoPointMap_inverse hpq hcover y hy]
    exact ((twoPointMap_strictMonoOn hab hpq hcover).lt_iff_lt hx hy).mp hxy
  forward_mem := by
    intro x _hx
    by_cases hxa : x = a
    · simpa only [twoPointMap, ite_eq_left hxa] using hp
    · simpa only [twoPointMap, ite_eq_right hxa] using hq
  backward_forward := twoPointMap_inverse hpq hcover

structure FourIn (Y₀ : Set M) where
  first : M
  middle₁ : M
  middle₂ : M
  last : M
  first_lt : first < middle₁
  middle_lt : middle₁ < middle₂
  last_lt : middle₂ < last
  first_mem : first ∈ Y₀
  middle₁_mem : middle₁ ∈ Y₀
  middle₂_mem : middle₂ ∈ Y₀
  last_mem : last ∈ Y₀

namespace FourIn

def support {Y₀ : Set M} (P : FourIn Y₀) : Set M :=
  {x | x = P.first ∨ x = P.middle₁ ∨ x = P.middle₂ ∨ x = P.last}

theorem support_subset {Y₀ : Set M} (P : FourIn Y₀) : P.support ⊆ Y₀ := by
  rintro x (rfl | rfl | rfl | rfl)
  · exact P.first_mem
  · exact P.middle₁_mem
  · exact P.middle₂_mem
  · exact P.last_mem

theorem middle_mem_support {Y₀ : Set M} (P : FourIn Y₀) {x : M}
    (hx : x = P.middle₁ ∨ x = P.middle₂) : x ∈ P.support :=
  hx.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inl h)))

theorem exists_pair_preserving {Y₀ D : Set M} (P : FourIn Y₀)
    (γ : M → M) (hγ : StrictMonoOn γ D)
    (hrange : ∀ x ∈ D, γ x = P.middle₁ ∨ γ x = P.middle₂)
    (s : Pair M) (r₀ r₁ : Prop) (h₀ : r₀ → s.left ∈ D) (h₁ : r₁ → s.right ∈ D) :
    ∃ s' : Pair M, s'.In P.support ∧
      (r₀ → s'.left = γ s.left) ∧ (r₁ → s'.right = γ s.right) := by
  classical
  by_cases hr₀ : r₀
  · by_cases hr₁ : r₁
    · exact ⟨⟨γ s.left, γ s.right, hγ (h₀ hr₀) (h₁ hr₁) s.increasing⟩,
        ⟨P.middle_mem_support (hrange _ (h₀ hr₀)), P.middle_mem_support (hrange _ (h₁ hr₁))⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have hlt : γ s.left < P.last := by
        rcases hrange _ (h₀ hr₀) with he | he
        · exact he ▸ lt_trans P.middle_lt P.last_lt
        · exact he ▸ P.last_lt
      exact ⟨⟨γ s.left, P.last, hlt⟩,
        ⟨P.middle_mem_support (hrange _ (h₀ hr₀)), Or.inr (Or.inr (Or.inr rfl))⟩,
        fun _ ↦ rfl, fun h ↦ (hr₁ h).elim⟩
  · by_cases hr₁ : r₁
    · have hlt : P.first < γ s.right := by
        rcases hrange _ (h₁ hr₁) with he | he
        · exact he ▸ P.first_lt
        · exact he ▸ lt_trans P.first_lt P.middle_lt
      exact ⟨⟨P.first, γ s.right, hlt⟩,
        ⟨Or.inl rfl, P.middle_mem_support (hrange _ (h₁ hr₁))⟩,
        fun h ↦ (hr₀ h).elim, fun _ ↦ rfl⟩
    · exact ⟨⟨P.first, P.middle₁, P.first_lt⟩,
        ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩,
        fun h ↦ (hr₀ h).elim, fun h ↦ (hr₁ h).elim⟩

end FourIn

end Pigeonhole_Principle.Thinning
