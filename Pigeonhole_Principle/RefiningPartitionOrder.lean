module

public import Pigeonhole_Principle.Arithmetic

@[expose] public section

namespace Pigeonhole_Principle

structure RefiningPartitionOrder (ι α : Type*) [LinearOrder ι] [LinearOrder α] where
  domain : α → Prop
  equiv : ι → α → α → Prop
  equiv_refl : ∀ (B : ι) {x : α}, domain x → equiv B x x
  equiv_symm : ∀ (B : ι) {x y : α}, domain x → domain y →
    equiv B x y → equiv B y x
  equiv_trans : ∀ (B : ι) {x y z : α}, domain x → domain y → domain z →
    equiv B x y → equiv B y z → equiv B x z
  split : α → α → ι
  split_symm : ∀ {x y : α}, domain x → domain y → split x y = split y x
  equiv_iff_lt_split : ∀ (B : ι) {x y : α}, domain x → domain y → x ≠ y →
    (equiv B x y ↔ B < split x y)
  repr : ι → α → α
  repr_eq_iff : ∀ (B : ι) {x y : α}, domain x → domain y →
    (repr B x = repr B y ↔ equiv B x y)

namespace RefiningPartitionOrder

variable {ι α : Type*} [LinearOrder ι] [LinearOrder α]
variable (P : RefiningPartitionOrder ι α)

def Compare (x y : α) : Prop :=
  x ≠ y ∧ P.repr (P.split x y) x < P.repr (P.split x y) y

theorem equiv_mono {B C : ι} (hBC : B ≤ C) {x y : α}
    (hx : P.domain x) (hy : P.domain y) (h : P.equiv C x y) : P.equiv B x y := by
  by_cases heq : x = y
  · subst y
    exact P.equiv_refl B hx
  · exact (P.equiv_iff_lt_split B hx hy heq).mpr
      (lt_of_le_of_lt hBC ((P.equiv_iff_lt_split C hx hy heq).mp h))

theorem compare_irrefl (x : α) : ¬ P.Compare x x := fun h ↦ h.1 rfl

theorem compare_asymm {x y : α} (hx : P.domain x) (hy : P.domain y)
    (hxy : P.Compare x y) : ¬ P.Compare y x := by
  intro hyx
  have hs := P.split_symm hx hy
  exact (not_lt_of_gt hxy.2) (hs ▸ hyx.2)

theorem compare_trichotomy {x y : α} (hx : P.domain x) (hy : P.domain y) :
    P.Compare x y ∨ x = y ∨ P.Compare y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  have hne : P.repr (P.split x y) x ≠ P.repr (P.split x y) y := by
    intro hr
    have he := (P.repr_eq_iff _ hx hy).mp hr
    exact (lt_irrefl _) ((P.equiv_iff_lt_split _ hx hy hxy).mp he)
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨hxy, h⟩
  · exact Or.inr (Or.inr ⟨Ne.symm hxy, P.split_symm hy hx ▸ h⟩)

theorem compare_of_ne {x y : α} (hx : P.domain x) (hy : P.domain y) (hxy : x ≠ y) :
    P.Compare x y ∨ P.Compare y x := by
  rcases P.compare_trichotomy hx hy with h | h | h
  · exact Or.inl h
  · exact (hxy h).elim
  · exact Or.inr h

theorem min_split_le_split {x y z : α}
    (hx : P.domain x) (hy : P.domain y) (hz : P.domain z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    min (P.split x y) (P.split y z) ≤ P.split x z := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  have h1 : P.split x z < P.split x y := hlt.trans_le (min_le_left _ _)
  have h2 : P.split x z < P.split y z := hlt.trans_le (min_le_right _ _)
  have he1 := (P.equiv_iff_lt_split _ hx hy hxy).mpr h1
  have he2 := (P.equiv_iff_lt_split _ hy hz hyz).mpr h2
  have he := P.equiv_trans _ hx hy hz he1 he2
  exact (lt_irrefl _) ((P.equiv_iff_lt_split _ hx hz hxz).mp he)

theorem split_eq_left_of_lt {x y z : α}
    (hx : P.domain x) (hy : P.domain y) (hz : P.domain z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hlt : P.split x y < P.split y z) : P.split x z = P.split x y := by
  apply le_antisymm
  · have h := P.min_split_le_split hx hz hy hxz (Ne.symm hyz) hxy
    rw [P.split_symm hz hy] at h
    rcases min_le_iff.mp h with h | h
    · exact h
    · exact (not_le_of_gt hlt h).elim
  · simpa only [min_eq_left hlt.le] using
      P.min_split_le_split hx hy hz hxy hyz hxz

theorem split_eq_right_of_lt {x y z : α}
    (hx : P.domain x) (hy : P.domain y) (hz : P.domain z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hlt : P.split y z < P.split x y) : P.split x z = P.split y z := by
  have h := P.split_eq_left_of_lt hz hy hx (Ne.symm hyz) (Ne.symm hxy)
    (Ne.symm hxz)
  rw [P.split_symm hz hy, P.split_symm hy hx, P.split_symm hz hx] at h
  exact h hlt

theorem compare_trans_split {x y z : α}
    (hx : P.domain x) (hy : P.domain y) (hz : P.domain z)
    (hxy : P.Compare x y) (hyz : P.Compare y z) :
    P.Compare x z ∧ P.split x z ≤ max (P.split x y) (P.split y z) := by
  have hxz : x ≠ z := by
    intro heq
    subst z
    exact P.compare_asymm hx hy hxy hyz
  rcases lt_trichotomy (P.split x y) (P.split y z) with hlt | heq | hgt
  · have hs := P.split_eq_left_of_lt hx hy hz hxy.1 hyz.1 hxz hlt
    have he := (P.equiv_iff_lt_split _ hy hz hyz.1).mpr hlt
    have hr := (P.repr_eq_iff _ hy hz).mpr he
    refine ⟨⟨hxz, ?_⟩, ?_⟩
    · rw [hs]
      exact hxy.2.trans_eq hr
    · rw [hs]
      exact le_max_left _ _
  · have hr : P.repr (P.split x y) x < P.repr (P.split x y) z :=
      hxy.2.trans (heq ▸ hyz.2)
    have hsep : ¬ P.equiv (P.split x y) x z := by
      intro he
      exact (ne_of_lt hr) ((P.repr_eq_iff _ hx hz).mpr he)
    have hu : P.split x z ≤ P.split x y := by
      apply le_of_not_gt
      intro h
      exact hsep ((P.equiv_iff_lt_split _ hx hz hxz).mpr h)
    have hl : P.split x y ≤ P.split x z := by
      simpa only [heq, min_self] using
        P.min_split_le_split hx hy hz hxy.1 hyz.1 hxz
    have hs := le_antisymm hu hl
    refine ⟨⟨hxz, ?_⟩, hu.trans (le_max_left _ _)⟩
    simpa only [hs] using hr
  · have hs := P.split_eq_right_of_lt hx hy hz hxy.1 hyz.1 hxz hgt
    have he := (P.equiv_iff_lt_split _ hx hy hxy.1).mpr hgt
    have hr := (P.repr_eq_iff _ hx hy).mpr he
    refine ⟨⟨hxz, ?_⟩, ?_⟩
    · rw [hs, hr]
      exact hyz.2
    · rw [hs]
      exact le_max_right _ _

theorem compare_trans {x y z : α}
    (hx : P.domain x) (hy : P.domain y) (hz : P.domain z)
    (hxy : P.Compare x y) (hyz : P.Compare y z) : P.Compare x z :=
  (P.compare_trans_split hx hy hz hxy hyz).1

theorem equiv_convex {x y z : α} (B : ι)
    (hx : P.domain x) (hy : P.domain y) (hz : P.domain z)
    (hxy : P.Compare x y) (hyz : P.Compare y z) (hxz : P.equiv B x z) :
    P.equiv B x y ∧ P.equiv B y z := by
  obtain ⟨hxz', hs⟩ := P.compare_trans_split hx hy hz hxy hyz
  have hB := (P.equiv_iff_lt_split _ hx hz hxz'.1).mp hxz
  have hm := hB.trans_le hs
  rcases lt_max_iff.mp hm with h1 | h2
  · have he1 := (P.equiv_iff_lt_split _ hx hy hxy.1).mpr h1
    exact ⟨he1, P.equiv_trans B hy hx hz (P.equiv_symm B hx hy he1) hxz⟩
  · have he2 := (P.equiv_iff_lt_split _ hy hz hyz.1).mpr h2
    exact ⟨P.equiv_trans B hx hz hy hxz (P.equiv_symm B hy hz he2), he2⟩

theorem compare_of_equiv {x y x' y' : α} (B : ι)
    (hx : P.domain x) (hy : P.domain y) (hx' : P.domain x') (hy' : P.domain y')
    (hxy : P.Compare x y) (hsep : ¬ P.equiv B x y)
    (hxx' : P.equiv B x' x) (hyy' : P.equiv B y' y) : P.Compare x' y' := by
  have hne : x' ≠ y' := by
    intro heq
    subst y'
    exact hsep (P.equiv_trans B hx hx' hy (P.equiv_symm B hx' hx hxx') hyy')
  rcases P.compare_of_ne hx' hy' hne with h | h
  · exact h
  have hy'x : y' ≠ x := by
    intro heq
    subst y'
    exact hsep hyy'
  rcases P.compare_of_ne hx hy' (Ne.symm hy'x) with hxy' | hy'x'
  · have hv := (P.equiv_convex B hx hy' hx' hxy' h
      (P.equiv_symm B hx' hx hxx')).1
    exact (hsep (P.equiv_trans B hx hy' hy hv hyy')).elim
  · have hv := (P.equiv_convex B hy' hx hy hy'x' hxy hyy').2
    exact (hsep hv).elim

theorem compare_strictTotalOrder :
    IsStrictTotalOrder {x : α // P.domain x}
      (fun x y ↦ P.Compare x.val y.val) where
  irrefl x := P.compare_irrefl x.val
  trans x y z := P.compare_trans x.property y.property z.property
  trichotomous x y := by
    intro hxy hyx
    rcases P.compare_trichotomy x.property y.property with h | h | h
    · exact (hxy h).elim
    · exact Subtype.ext h
    · exact (hyx h).elim

end RefiningPartitionOrder

end Pigeonhole_Principle
