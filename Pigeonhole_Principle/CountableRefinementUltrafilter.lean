module

public import Pigeonhole_Principle.SparseRequirements
public import Pigeonhole_Principle.SyntaxCountability

@[expose] public section

namespace Pigeonhole_Principle

theorem exists_ultrafilter_of_countable_refinements
    {C R X : Type*} [Countable R] [Nonempty R]
    (support : C → Set X) (hsupport : ∀ c, (support c).Nonempty)
    (Good : R → C → Prop)
    (hstep : ∀ c r, ∃ d, support d ⊆ support c ∧ Good r d) (initial : C) :
    ∃ U : Ultrafilter X, support initial ∈ U ∧
      ∀ r, ∃ c, Good r c ∧ support c ∈ U := by
  classical
  obtain ⟨enumerate, henum⟩ := exists_surjective_nat R
  choose next hsub hgood using hstep
  let sequence : ℕ → C := Nat.rec initial (fun j c ↦ next c (enumerate j))
  have hzero : sequence 0 = initial := rfl
  have hsucc (j : ℕ) : sequence (j + 1) = next (sequence j) (enumerate j) := rfl
  have hmono (i j : ℕ) (hij : i ≤ j) : support (sequence j) ⊆ support (sequence i) := by
    induction j, hij using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact (hsub (sequence j) (enumerate j)).trans ih
  let B : FilterBasis X := {
    sets := Set.range (fun j ↦ support (sequence j))
    nonempty := ⟨support (sequence 0), ⟨0, rfl⟩⟩
    inter_sets := by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      refine ⟨support (sequence (max i j)), ⟨max i j, rfl⟩, ?_⟩
      intro x hx
      exact ⟨hmono i _ (le_max_left _ _) hx, hmono j _ (le_max_right _ _) hx⟩ }
  have hne : Filter.NeBot B.filter := by
    refine ⟨fun hbot ↦ ?_⟩
    have hempty : (∅ : Set X) ∈ B.filter := by rw [hbot]; exact Filter.mem_bot
    obtain ⟨_, ⟨j, rfl⟩, hbad⟩ := B.mem_filter_iff.mp hempty
    obtain ⟨x, hx⟩ := hsupport (sequence j)
    exact hbad hx
  let _ : Filter.NeBot B.filter := hne
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le B.filter
  have hmem (j : ℕ) : support (sequence j) ∈ U :=
    hU (B.mem_filter_of_mem ⟨j, rfl⟩)
  refine ⟨U, hzero ▸ hmem 0, ?_⟩
  intro r
  obtain ⟨j, rfl⟩ := henum r
  exact ⟨sequence (j + 1), hsucc j ▸ hgood (sequence j) (enumerate j), hmem (j + 1)⟩

end Pigeonhole_Principle
