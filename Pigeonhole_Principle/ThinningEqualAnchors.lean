module

public import Pigeonhole_Principle.ThinningRelevantCoordinates

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M] {Label : Type*}

def HasRightGaps (Y Y₀ : Set M) : Prop :=
  ∀ a ∈ Y₀, ∃ a' ∈ Y, a < a' ∧ ∀ b ∈ Y₀, a < b → a' < b

def rightMove (a a' x : M) : M := if x = a then a' else x

theorem rightMove_strictMonoOn {Y₀ : Set M} {a a' : M} (haa' : a < a')
    (hgap : ∀ b ∈ Y₀, a < b → a' < b) : StrictMonoOn (rightMove a a') Y₀ := by
  intro x _hx y hy hxy
  by_cases hx : x = a
  · subst x
    have hyne : y ≠ a := ne_of_gt hxy
    simpa [rightMove, hyne] using hgap y hy hxy
  · by_cases hy' : y = a
    · subst y
      simpa [rightMove, hx] using lt_trans hxy haa'
    · simpa only [rightMove, ite_eq_right hx, ite_eq_right hy'] using hxy

theorem rightMove_mem {Y Y₀ : Set M} (hsub : Y₀ ⊆ Y) {a a' x : M}
    (ha' : a' ∈ Y) (hx : x ∈ Y₀) : rightMove a a' x ∈ Y := by
  by_cases he : x = a
  · simpa only [rightMove, ite_eq_left he] using ha'
  · simpa only [rightMove, ite_eq_right he] using hsub hx

namespace PatternHomogeneous

variable {F : Label → Pair M → M} {Y Y₀ : Set M}

theorem anchor_subset_of_eq (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (hsub : Y₀ ⊆ Y) (hgaps : HasRightGaps Y Y₀) (α β : Label)
    (s r : Pair M) (hs : s.In Y₀) (hr : r.In Y₀) (heq : F α s = F β r) :
    Anchor F T α s ⊆ Anchor F T β r := by
  intro a ha
  by_contra hnot
  have haY₀ : a ∈ Y₀ := by
    rcases anchor_subset_pair F T α s ha with rfl | rfl
    · exact hs.1
    · exact hs.2
  obtain ⟨a', ha'Y, haa', hgap⟩ := hgaps a haY₀
  let f := rightMove a a'
  have hf : StrictMonoOn f Y₀ := rightMove_strictMonoOn haa' hgap
  let s' := s.mapOn hs f hf
  let r' := r.mapOn hr f hf
  have hsY : s.In Y := ⟨hsub hs.1, hsub hs.2⟩
  have hrY : r.In Y := ⟨hsub hr.1, hsub hr.2⟩
  have hs'Y : s'.In Y :=
    ⟨rightMove_mem hsub ha'Y hs.1, rightMove_mem hsub ha'Y hs.2⟩
  have hr'Y : r'.In Y :=
    ⟨rightMove_mem hsub ha'Y hr.1, rightMove_mem hsub ha'Y hr.2⟩
  have hmap : F α s' = F β r' :=
    (h α β s r s' r' hsY hrY hs'Y hr'Y
      (SamePattern.of_mapOn s r hs hr f hf)).mp heq
  have hrvalue : F β r' = F β r := by
    apply h.eq_of_agree_relevant T β r' r hr'Y hrY
    · intro hrel
      have hne : r.left ≠ a := by
        intro he
        exact hnot (Or.inl ⟨hrel, he.symm⟩)
      exact ite_eq_right hne
    · intro hrel
      have hne : r.right ≠ a := by
        intro he
        exact hnot (Or.inr ⟨hrel, he.symm⟩)
      exact ite_eq_right hne
  have hsvalue : F α s = F α s' := heq.trans (hrvalue.symm.trans hmap.symm)
  rcases ha with ⟨hrel, ha⟩ | ⟨hrel, ha⟩
  · have hright : s.right ≠ a := by
      intro he
      exact s.increasing.ne (ha.symm.trans he.symm)
    have hsright : s.right = s'.right := (ite_eq_right hright).symm
    have hsleft : s.left ≠ s'.left := by
      change s.left ≠ rightMove a a' s.left
      rw [rightMove, ite_eq_left ha.symm]
      exact (ha ▸ haa').ne
    exact (h.ne_of_first_changed T α hrel s s' hsY hs'Y hsright hsleft) hsvalue
  · have hleft : s.left ≠ a := by
      intro he
      exact s.increasing.ne (he.trans ha)
    have hsleft : s.left = s'.left := (ite_eq_right hleft).symm
    have hsright : s.right ≠ s'.right := by
      change s.right ≠ rightMove a a' s.right
      rw [rightMove, ite_eq_left ha.symm]
      exact (ha ▸ haa').ne
    exact (h.ne_of_second_changed T α hrel s s' hsY hs'Y hsleft hsright) hsvalue

theorem equal_anchors (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (hsub : Y₀ ⊆ Y) (hgaps : HasRightGaps Y Y₀) (α β : Label)
    (s r : Pair M) (hs : s.In Y₀) (hr : r.In Y₀) (heq : F α s = F β r) :
    Anchor F T α s = Anchor F T β r :=
  Set.Subset.antisymm
    (h.anchor_subset_of_eq T hsub hgaps α β s r hs hr heq)
    (h.anchor_subset_of_eq T hsub hgaps β α r s hr hs heq.symm)

end PatternHomogeneous

end Pigeonhole_Principle.Thinning
