module

public import Pigeonhole_Principle.ElementaryEmbeddings

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]

structure IsCut (I : Set M) : Prop where
  nonempty : I.Nonempty
  proper : ∃ b : M, b ∉ I
  downward : ∀ {a b : M}, a ∈ I → b ≤ a → b ∈ I
  succ_closed : ∀ {a : M}, a ∈ I → a + 1 ∈ I

def CutDown (e : M → N) (I : Set M) : Set N :=
  {x : N | ∃ a : M, a ∈ I ∧ x ≤ e a}

def LeavesCutUnfilled (e : M → N) (I : Set M) : Prop :=
  ∀ x : N, (∃ a : M, a ∈ I ∧ x ≤ e a) ∨
    (∃ b : M, b ∉ I ∧ e b ≤ x)

theorem IsCut.lt_of_mem_of_notMem {I : Set M} (hI : IsCut I)
    {a b : M} (ha : a ∈ I) (hb : b ∉ I) : a < b := by
  by_contra h
  exact hb (hI.downward ha (le_of_not_gt h))

theorem LeavesCutUnfilled.refl (I : Set M) : LeavesCutUnfilled (id : M → M) I := by
  intro x
  by_cases hx : x ∈ I
  · exact Or.inl ⟨x, hx, le_rfl⟩
  · exact Or.inr ⟨x, hx, le_rfl⟩

theorem IsCut.cutDown {I : Set M} {e : M → N}
    (hI : IsCut I) (he : StrictMono e) (hsucc : ∀ a : M, e (a + 1) = e a + 1) :
    IsCut (CutDown e I) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hI.nonempty
    exact ⟨e a, a, ha, le_rfl⟩
  · obtain ⟨b, hb⟩ := hI.proper
    refine ⟨e b, ?_⟩
    rintro ⟨a, ha, hba⟩
    exact hb (hI.downward ha (he.le_iff_le.mp hba))
  · intro x y hx hyx
    obtain ⟨a, ha, hxa⟩ := hx
    exact ⟨a, ha, hyx.trans hxa⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨a + 1, hI.succ_closed ha, ?_⟩
    rw [hsucc]
    exact add_le_add hxa (le_refl 1)

theorem IsCut.not_mem_cutDown_iff {I : Set M} {e : M → N}
    (hI : IsCut I) (he : StrictMono e)
    (hU : LeavesCutUnfilled e I) (x : N) :
    x ∉ CutDown e I ↔ ∃ b : M, b ∉ I ∧ e b ≤ x := by
  constructor
  · intro hx
    rcases hU x with hl | hr
    · exact (hx hl).elim
    · exact hr
  · rintro ⟨b, hb, hbx⟩ ⟨a, ha, hxa⟩
    exact hb (hI.downward ha (he.le_iff_le.mp (hbx.trans hxa)))

theorem IsCut.cutDown_compl_eq {I : Set M} {e : M → N}
    (hI : IsCut I) (he : StrictMono e) (hU : LeavesCutUnfilled e I) :
    (CutDown e I)ᶜ = {x : N | ∃ b : M, b ∉ I ∧ e b ≤ x} := by
  ext x
  exact hI.not_mem_cutDown_iff he hU x

theorem LeavesCutUnfilled.comp {I : Set M} {e : M → N} {f : N → P}
    (hMN : LeavesCutUnfilled e I) (hNP : LeavesCutUnfilled f (CutDown e I))
    (hI : IsCut I) (he : StrictMono e) (hf : Monotone f) :
    LeavesCutUnfilled (f ∘ e) I := by
  intro x
  rcases hNP x with ⟨a', ha', hxa'⟩ | ⟨b', hb', hb'x⟩
  · obtain ⟨a, ha, ha'a⟩ := ha'
    exact Or.inl ⟨a, ha, hxa'.trans (hf ha'a)⟩
  · obtain ⟨b, hb, hbb'⟩ := (hI.not_mem_cutDown_iff he hMN b').mp hb'
    exact Or.inr ⟨b, hb, (hf hbb').trans hb'x⟩

theorem IsCut.cutDown_elementary {I : Set M} {e : M → N} {k : ℕ}
    (hI : IsCut I) (he : IsSigmaElementary k e) : IsCut (CutDown e I) :=
  hI.cutDown he.strictMono (fun a ↦ by rw [he.map_add, he.map_one])

end Pigeonhole_Principle
