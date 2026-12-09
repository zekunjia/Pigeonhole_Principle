module

public import Pigeonhole_Principle.ThinningTwoAnchors

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M] {Λ : Type*}

def TripleIn.values {S : Set M} (T : TripleIn S) : Fin 3 → M :=
  ![T.first, T.middle, T.last]

theorem TripleIn.values_mem {S : Set M} (T : TripleIn S) (c : Fin 3) :
    T.values c ∈ S := by
  fin_cases c
  · exact T.first_mem
  · exact T.middle_mem
  · exact T.last_mem

theorem TripleIn.values_strictMono {S : Set M} (T : TripleIn S) :
    StrictMono T.values := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact T.first_lt_middle
  · exact lt_trans T.first_lt_middle T.middle_lt_last
  · exact T.middle_lt_last

theorem TripleIn.cover_three {S : Set M} (T : TripleIn S)
    (x y z : M) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ∃ U : TripleIn S, (∃ c, U.values c = x) ∧
      (∃ c, U.values c = y) ∧ (∃ c, U.values c = z) := by
  classical
  let A : Finset M := {x, y, z}
  let B : Finset M := A ∪ {T.first, T.middle, T.last}
  have hcard : 3 ≤ B.card := by
    have ht : ({T.first, T.middle, T.last} : Finset M).card = 3 := by
      simp [T.first_lt_middle.ne, T.middle_lt_last.ne,
        (lt_trans T.first_lt_middle T.middle_lt_last).ne]
    rw [← ht]
    exact Finset.card_le_card Finset.subset_union_right
  obtain ⟨C, hAC, hCB, hC⟩ := Finset.exists_subsuperset_card_eq
    (show A ⊆ B from Finset.subset_union_left)
    (show A.card ≤ 3 from Finset.card_le_three) hcard
  let e : Fin 3 ≃o C := C.orderIsoOfFin hC
  have hCS : ∀ u ∈ C, u ∈ S := by
    intro u hu
    have hb := hCB hu
    simp only [B, A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact hx
    · exact hy
    · exact hz
    · exact T.first_mem
    · exact T.middle_mem
    · exact T.last_mem
  let U : TripleIn S :=
    { first := (e 0).val, middle := (e 1).val, last := (e 2).val
      first_lt_middle := e.strictMono (by decide)
      middle_lt_last := e.strictMono (by decide)
      first_mem := hCS _ (e 0).property
      middle_mem := hCS _ (e 1).property
      last_mem := hCS _ (e 2).property }
  have he : ∀ c, U.values c = (e c).val := by intro c; fin_cases c <;> rfl
  have hm : ∀ u ∈ A, ∃ c, U.values c = u := by
    intro u hu
    refine ⟨e.symm ⟨u, hAC hu⟩, ?_⟩
    rw [he, e.apply_symm_apply]
  exact ⟨U, hm x (by simp [A]), hm y (by simp [A]), hm z (by simp [A])⟩

def component (F : Λ → Pair M → Fin 3 → M) (α : Λ × Fin 3) (s : Pair M) : M :=
  F α.1 s α.2

def IncreasingTripleMaps (F : Λ → Pair M → Fin 3 → M) (Y : Set M) : Prop :=
  ∀ ℓ s, s.In Y → StrictMono (F ℓ s)

def TripleImageClique (F : Λ → Pair M → Fin 3 → M) (Y S : Set M) : Prop :=
  ∀ U : TripleIn S, ∃ ℓ s, s.In Y ∧ ∀ c, F ℓ s c = U.values c

def CliqueAnchors (F : Λ → Pair M → Fin 3 → M) {Y : Set M} (T : TripleIn Y)
    (Y₀ S : Set M) : Set M :=
  {a | ∃ α s, s.In Y₀ ∧ component F α s ∈ S ∧ a ∈ Anchor (component F) T α s}

theorem cliqueAnchors_subset {F : Λ → Pair M → Fin 3 → M} {Y Y₀ S : Set M}
    (T : TripleIn Y) : CliqueAnchors F T Y₀ S ⊆ Y₀ := by
  rintro a ⟨α, s, hs, _hv, ha⟩
  rcases anchor_subset_pair (component F) T α s ha with rfl | rfl
  · exact hs.1
  · exact hs.2

theorem TripleImageClique.exists_occurrence {F : Λ → Pair M → Fin 3 → M}
    {Y₀ S : Set M} (hC : TripleImageClique F Y₀ S) (T : TripleIn S)
    {v : M} (hv : v ∈ S) :
    ∃ α s, s.In Y₀ ∧ component F α s = v := by
  obtain ⟨U, ⟨c, hc⟩, _hy, _hz⟩ := T.cover_three v v v hv hv hv
  obtain ⟨ℓ, s, hs, hF⟩ := hC U
  exact ⟨(ℓ, c), s, hs, (hF c).trans hc⟩

theorem cliqueAnchors_noThree {F : Λ → Pair M → Fin 3 → M} {Y Y₀ S : Set M}
    (h : PatternHomogeneous (component F) Y) (T : TripleIn Y)
    (hsub : Y₀ ⊆ Y) (hgaps : HasRightGaps Y Y₀)
    (hC : TripleImageClique F Y₀ S) (TS : TripleIn S) :
    NoThree (CliqueAnchors F T Y₀ S) := by
  rintro a ⟨α, s, hs, hv, ha⟩ b ⟨β, r, hr, hw, hb⟩ c ⟨δ, t, ht, hu, hc⟩
  obtain ⟨U, ⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩ :=
    TS.cover_three _ _ _ hv hw hu
  obtain ⟨ℓ, p, hp, hFp⟩ := hC U
  have ha' : a = p.left ∨ a = p.right := by
    have he : component F α s = component F (ℓ, i) p := (hFp i).trans hi |>.symm
    have heA := h.equal_anchors T hsub hgaps α (ℓ, i) s p hs hp he
    exact anchor_subset_pair (component F) T (ℓ, i) p (heA ▸ ha)
  have hb' : b = p.left ∨ b = p.right := by
    have he : component F β r = component F (ℓ, j) p := (hFp j).trans hj |>.symm
    have heA := h.equal_anchors T hsub hgaps β (ℓ, j) r p hr hp he
    exact anchor_subset_pair (component F) T (ℓ, j) p (heA ▸ hb)
  have hc' : c = p.left ∨ c = p.right := by
    have he : component F δ t = component F (ℓ, k) p := (hFp k).trans hk |>.symm
    have heA := h.equal_anchors T hsub hgaps δ (ℓ, k) t p ht hp he
    exact anchor_subset_pair (component F) T (ℓ, k) p (heA ▸ hc)
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> simp

end Pigeonhole_Principle.Thinning
