module

public import Pigeonhole_Principle.ThinningPatternExtension

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M] {Label : Type*}

def Admissible (F : Label → Pair M → M) {Y : Set M} (T : TripleIn Y)
    (γ : M → M) (α : Label) (s s' : Pair M) : Prop :=
  (RelevantFirst F T α → s'.left = γ s.left) ∧
    (RelevantSecond F T α → s'.right = γ s.right)

theorem admissible_anchor (F : Label → Pair M → M) {Y : Set M} (T : TripleIn Y)
    (γ : M → M) (α : Label) (s s' : Pair M) (hadm : Admissible F T γ α s s') :
    Anchor F T α s' = γ '' Anchor F T α s := by
  ext y
  constructor
  · rintro (⟨hr, he⟩ | ⟨hr, he⟩)
    · exact ⟨s.left, Or.inl ⟨hr, rfl⟩, ((hadm.1 hr).symm.trans he.symm)⟩
    · exact ⟨s.right, Or.inr ⟨hr, rfl⟩, ((hadm.2 hr).symm.trans he.symm)⟩
  · rintro ⟨x, (⟨hr, rfl⟩ | ⟨hr, rfl⟩), rfl⟩
    · exact Or.inl ⟨hr, (hadm.1 hr).symm⟩
    · exact Or.inr ⟨hr, (hadm.2 hr).symm⟩

namespace PatternHomogeneous

variable {F : Label → Pair M → M} {Y Y₀ D : Set M}

theorem transport_eq (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (hsub : Y₀ ⊆ Y) (hgaps : HasRightGaps Y Y₀) (hroom : HasTwoSidedRoom Y Y₀)
    (γ : M → M) (hγ : StrictMonoOn γ D) (hγmem : ∀ x ∈ D, γ x ∈ Y₀)
    (α β : Label) (s r s' r' : Pair M)
    (hs : s.In Y₀) (hr : r.In Y₀) (hs' : s'.In Y) (hr' : r'.In Y)
    (hDs : Anchor F T α s ⊆ D) (_hDr : Anchor F T β r ⊆ D)
    (hadmS : Admissible F T γ α s s') (hadmR : Admissible F T γ β r r')
    (heq : F α s = F β r) : F α s' = F β r' := by
  have hanchor := h.equal_anchors T hsub hgaps α β s r hs hr heq
  have hγA : StrictMonoOn γ (Anchor F T α s) := fun _ hx _ hy hxy ↦
    hγ (hDs hx) (hDs hy) hxy
  obtain ⟨s'', r'', hs'', hr'', hpattern, hsl, hsr, hrl, hrr⟩ :=
    exists_pattern_extension hsub hroom s r ⟨hsub hs.1, hsub hs.2⟩
      ⟨hsub hr.1, hsub hr.2⟩
      (fun _ hx ↦ anchor_subset_pair F T α s hx)
      (fun _ hx ↦ anchor_subset_pair F T β r (hanchor ▸ hx))
      γ hγA (fun _ hx ↦ hγmem _ (hDs hx))
  have hleft : F α s'' = F α s' := by
    apply h.eq_of_agree_relevant T α s'' s' hs'' hs'
    · intro hrel
      exact (hsl (Or.inl ⟨hrel, rfl⟩)).trans (hadmS.1 hrel).symm
    · intro hrel
      exact (hsr (Or.inr ⟨hrel, rfl⟩)).trans (hadmS.2 hrel).symm
  have hright : F β r'' = F β r' := by
    apply h.eq_of_agree_relevant T β r'' r' hr'' hr'
    · intro hrel
      have hx : r.left ∈ Anchor F T α s := hanchor.symm ▸ Or.inl ⟨hrel, rfl⟩
      exact (hrl hx).trans (hadmR.1 hrel).symm
    · intro hrel
      have hx : r.right ∈ Anchor F T α s := hanchor.symm ▸ Or.inr ⟨hrel, rfl⟩
      exact (hrr hx).trans (hadmR.2 hrel).symm
  have hmiddle := (h α β s r s'' r'' ⟨hsub hs.1, hsub hs.2⟩
    ⟨hsub hr.1, hsub hr.2⟩ hs'' hr'' hpattern).mp heq
  exact hleft.symm.trans (hmiddle.trans hright)

end PatternHomogeneous

structure AnchorMotion (Y₀ D : Set M) where
  forward : M → M
  backward : M → M
  forward_mono : StrictMonoOn forward D
  backward_mono : StrictMonoOn backward (forward '' D)
  forward_mem : ∀ x ∈ D, forward x ∈ Y₀
  backward_forward : ∀ x ∈ D, backward (forward x) = x

namespace AnchorMotion

variable {F : Label → Pair M → M} {Y Y₀ D : Set M}

theorem backward_mem (A : AnchorMotion Y₀ D) (hD : D ⊆ Y₀) :
    ∀ x ∈ A.forward '' D, A.backward x ∈ Y₀ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [A.backward_forward x hx]
  exact hD hx

theorem reverse_admissible (A : AnchorMotion Y₀ D) (T : TripleIn Y)
    (α : Label) (s s' : Pair M) (hD : Anchor F T α s ⊆ D)
    (hadm : Admissible F T A.forward α s s') :
    Admissible F T A.backward α s' s := by
  constructor
  · intro hrel
    rw [hadm.1 hrel, A.backward_forward _ (hD (Or.inl ⟨hrel, rfl⟩))]
  · intro hrel
    rw [hadm.2 hrel, A.backward_forward _ (hD (Or.inr ⟨hrel, rfl⟩))]

theorem values_eq_iff (A : AnchorMotion Y₀ D) (hD : D ⊆ Y₀)
    (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (hsub : Y₀ ⊆ Y) (hgaps : HasRightGaps Y Y₀) (hroom : HasTwoSidedRoom Y Y₀)
    (α β : Label) (s r s' r' : Pair M)
    (hs : s.In Y₀) (hr : r.In Y₀) (hs' : s'.In Y₀) (hr' : r'.In Y₀)
    (hDs : Anchor F T α s ⊆ D) (hDr : Anchor F T β r ⊆ D)
    (hadmS : Admissible F T A.forward α s s')
    (hadmR : Admissible F T A.forward β r r') :
    F α s = F β r ↔ F α s' = F β r' := by
  constructor
  · exact h.transport_eq T hsub hgaps hroom A.forward A.forward_mono A.forward_mem
      α β s r s' r' hs hr ⟨hsub hs'.1, hsub hs'.2⟩ ⟨hsub hr'.1, hsub hr'.2⟩
      hDs hDr hadmS hadmR
  · have hsD : Anchor F T α s' ⊆ A.forward '' D := by
      rw [admissible_anchor F T A.forward α s s' hadmS]
      exact Set.image_mono hDs
    have hrD : Anchor F T β r' ⊆ A.forward '' D := by
      rw [admissible_anchor F T A.forward β r r' hadmR]
      exact Set.image_mono hDr
    exact h.transport_eq T hsub hgaps hroom A.backward A.backward_mono (A.backward_mem hD)
      α β s' r' s r hs' hr' ⟨hsub hs.1, hsub hs.2⟩ ⟨hsub hr.1, hsub hr.2⟩
      hsD hrD (A.reverse_admissible T α s s' hDs hadmS)
      (A.reverse_admissible T β r r' hDr hadmR)

end AnchorMotion

end Pigeonhole_Principle.Thinning
