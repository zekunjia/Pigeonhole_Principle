module

public import Pigeonhole_Principle.ThinningPatterns

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M] {Label : Type*}

structure TripleIn (Y : Set M) where
  first : M
  middle : M
  last : M
  first_lt_middle : first < middle
  middle_lt_last : middle < last
  first_mem : first ∈ Y
  middle_mem : middle ∈ Y
  last_mem : last ∈ Y

namespace TripleIn

def firstTwo {Y : Set M} (T : TripleIn Y) : Pair M :=
  ⟨T.first, T.middle, T.first_lt_middle⟩

def outside {Y : Set M} (T : TripleIn Y) : Pair M :=
  ⟨T.first, T.last, lt_trans T.first_lt_middle T.middle_lt_last⟩

def lastTwo {Y : Set M} (T : TripleIn Y) : Pair M :=
  ⟨T.middle, T.last, T.middle_lt_last⟩

theorem firstTwo_in {Y : Set M} (T : TripleIn Y) : T.firstTwo.In Y :=
  ⟨T.first_mem, T.middle_mem⟩

theorem outside_in {Y : Set M} (T : TripleIn Y) : T.outside.In Y :=
  ⟨T.first_mem, T.last_mem⟩

theorem lastTwo_in {Y : Set M} (T : TripleIn Y) : T.lastTwo.In Y :=
  ⟨T.middle_mem, T.last_mem⟩

end TripleIn

def RelevantFirst (F : Label → Pair M → M) {Y : Set M} (T : TripleIn Y)
    (α : Label) : Prop := F α T.outside ≠ F α T.lastTwo

def RelevantSecond (F : Label → Pair M → M) {Y : Set M} (T : TripleIn Y)
    (α : Label) : Prop := F α T.firstTwo ≠ F α T.outside

def Anchor (F : Label → Pair M → M) {Y : Set M} (T : TripleIn Y)
    (α : Label) (s : Pair M) : Set M :=
  {x | (RelevantFirst F T α ∧ x = s.left) ∨ (RelevantSecond F T α ∧ x = s.right)}

theorem anchor_subset_pair (F : Label → Pair M → M) {Y : Set M}
    (T : TripleIn Y) (α : Label) (s : Pair M) {x : M}
    (hx : x ∈ Anchor F T α s) : x = s.left ∨ x = s.right :=
  hx.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)

namespace PatternHomogeneous

variable {F : Label → Pair M → M} {Y : Set M}

theorem first_change_iff (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (α : Label) {x y z : M} (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hxy : x < y) (hyz : y < z) :
    (F α ⟨x, z, lt_trans hxy hyz⟩ = F α ⟨y, z, hyz⟩) ↔
      ¬ RelevantFirst F T α := by
  simp only [RelevantFirst, ne_eq, not_not]
  exact (h α α T.outside T.lastTwo ⟨x, z, lt_trans hxy hyz⟩ ⟨y, z, hyz⟩
    T.outside_in T.lastTwo_in ⟨hx, hz⟩ ⟨hy, hz⟩
    (SamePattern.common_right T.first_lt_middle T.middle_lt_last hxy hyz)).symm

theorem second_change_iff (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (α : Label) {x y z : M} (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hxy : x < y) (hyz : y < z) :
    (F α ⟨x, y, hxy⟩ = F α ⟨x, z, lt_trans hxy hyz⟩) ↔
      ¬ RelevantSecond F T α := by
  simp only [RelevantSecond, ne_eq, not_not]
  exact (h α α T.firstTwo T.outside ⟨x, y, hxy⟩ ⟨x, z, lt_trans hxy hyz⟩
    T.firstTwo_in T.outside_in ⟨hx, hy⟩ ⟨hx, hz⟩
    (SamePattern.common_left T.first_lt_middle T.middle_lt_last hxy hyz)).symm

theorem eq_of_irrelevant_first (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (α : Label) (hn : ¬ RelevantFirst F T α) (s r : Pair M)
    (hs : s.In Y) (hr : r.In Y) (he : s.right = r.right) : F α s = F α r := by
  rcases s with ⟨x, z, hxz⟩
  rcases r with ⟨y, z', hyz⟩
  dsimp only at he
  subst z'
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact (h.first_change_iff T α hs.1 hr.1 hr.2 hxy hyz).mpr hn
  · subst y
    rfl
  · exact ((h.first_change_iff T α hr.1 hs.1 hs.2 hyx hxz).mpr hn).symm

theorem eq_of_irrelevant_second (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (α : Label) (hn : ¬ RelevantSecond F T α) (s r : Pair M)
    (hs : s.In Y) (hr : r.In Y) (he : s.left = r.left) : F α s = F α r := by
  rcases s with ⟨x, y, hxy⟩
  rcases r with ⟨x', z, hxz⟩
  dsimp only at he
  subst x'
  rcases lt_trichotomy y z with hyz | hyz | hzy
  · exact (h.second_change_iff T α hs.1 hs.2 hr.2 hxy hyz).mpr hn
  · subst z
    rfl
  · exact ((h.second_change_iff T α hr.1 hr.2 hs.2 hxz hzy).mpr hn).symm

theorem eq_of_agree_relevant (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (α : Label) (s r : Pair M) (hs : s.In Y) (hr : r.In Y)
    (hfirst : RelevantFirst F T α → s.left = r.left)
    (hsecond : RelevantSecond F T α → s.right = r.right) : F α s = F α r := by
  classical
  by_cases h0 : RelevantFirst F T α
  · by_cases h1 : RelevantSecond F T α
    · exact congrArg (F α) (Pair.ext (hfirst h0) (hsecond h1))
    · exact h.eq_of_irrelevant_second T α h1 s r hs hr (hfirst h0)
  · by_cases h1 : RelevantSecond F T α
    · exact h.eq_of_irrelevant_first T α h0 s r hs hr (hsecond h1)
    · let z := max s.right r.right
      have hz : z ∈ Y := by
        rcases le_total s.right r.right with he | he
        · simpa only [z, max_eq_right he] using hr.2
        · simpa only [z, max_eq_left he] using hs.2
      let s' : Pair M := ⟨s.left, z, lt_of_lt_of_le s.increasing (le_max_left _ _)⟩
      let r' : Pair M := ⟨r.left, z, lt_of_lt_of_le r.increasing (le_max_right _ _)⟩
      exact (h.eq_of_irrelevant_second T α h1 s s' hs ⟨hs.1, hz⟩ rfl).trans
        ((h.eq_of_irrelevant_first T α h0 s' r' ⟨hs.1, hz⟩ ⟨hr.1, hz⟩ rfl).trans
          (h.eq_of_irrelevant_second T α h1 r' r ⟨hr.1, hz⟩ hr rfl))

theorem ne_of_first_changed (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (α : Label) (hrel : RelevantFirst F T α) (s r : Pair M)
    (hs : s.In Y) (hr : r.In Y) (he : s.right = r.right)
    (hne : s.left ≠ r.left) : F α s ≠ F α r := by
  rcases s with ⟨x, z, hxz⟩
  rcases r with ⟨y, z', hyz⟩
  dsimp only at he hne
  subst z'
  intro heq
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact ((h.first_change_iff T α hs.1 hr.1 hr.2 hxy hyz).mp heq) hrel
  · exact ((h.first_change_iff T α hr.1 hs.1 hs.2 hyx hxz).mp heq.symm) hrel

theorem ne_of_second_changed (h : PatternHomogeneous F Y) (T : TripleIn Y)
    (α : Label) (hrel : RelevantSecond F T α) (s r : Pair M)
    (hs : s.In Y) (hr : r.In Y) (he : s.left = r.left)
    (hne : s.right ≠ r.right) : F α s ≠ F α r := by
  rcases s with ⟨x, y, hxy⟩
  rcases r with ⟨x', z, hxz⟩
  dsimp only at he hne
  subst x'
  intro heq
  rcases lt_or_gt_of_ne hne with hyz | hzy
  · exact ((h.second_change_iff T α hs.1 hs.2 hr.2 hxy hyz).mp heq) hrel
  · exact ((h.second_change_iff T α hr.1 hr.2 hs.2 hxz hzy).mp heq.symm) hrel

end PatternHomogeneous

end Pigeonhole_Principle.Thinning
