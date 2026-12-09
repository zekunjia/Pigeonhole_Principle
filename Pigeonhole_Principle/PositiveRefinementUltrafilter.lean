module

public import Pigeonhole_Principle.CountableRefinementUltrafilter

@[expose] public section

namespace Pigeonhole_Principle

theorem exists_positive_refinement_ultrafilter
    {ι C R : Type*} [Countable C] [Countable R]
    (support : C → Set ι) (Positive : C → Prop)
    (hne : ∀ c, Positive c → (support c).Nonempty)
    (hmono : ∀ c d, support c ⊆ support d → Positive c → Positive d)
    (hdecision : ∀ c, Positive c → ∀ d, ∃ e, Positive e ∧ support e ⊆ support c ∧
      (support e ⊆ support d ∨ support e ⊆ (support d)ᶜ))
    (Good : R → C → Prop)
    (hrow : ∀ c, Positive c → ∀ r, ∃ d, Positive d ∧ support d ⊆ support c ∧ Good r d)
    (initial : C) (hinitial : Positive initial) :
    ∃ U : Ultrafilter ι, support initial ∈ U ∧
      (∀ c, support c ∈ U → Positive c) ∧
      ∀ r, ∃ c, Positive c ∧ Good r c ∧ support c ∈ U := by
  classical
  let Condition := {c : C // Positive c}
  let Task := C ⊕ R
  let : Nonempty Task := ⟨Sum.inl initial⟩
  let Meets : Task → Condition → Prop := fun r c ↦ match r with
    | Sum.inl d => support c.1 ⊆ support d ∨ support c.1 ⊆ (support d)ᶜ
    | Sum.inr r => Good r c.1
  have hstep (c : Condition) (r : Task) :
      ∃ d : Condition, support d.1 ⊆ support c.1 ∧ Meets r d := by
    cases r with
    | inl d =>
      obtain ⟨e, he, hsub, hdec⟩ := hdecision c.1 c.2 d
      exact ⟨⟨e, he⟩, hsub, hdec⟩
    | inr r =>
      obtain ⟨d, hd, hsub, hgood⟩ := hrow c.1 c.2 r
      exact ⟨⟨d, hd⟩, hsub, hgood⟩
  obtain ⟨U, hinit, hreq⟩ := exists_ultrafilter_of_countable_refinements
    (fun c : Condition ↦ support c.1) (fun c ↦ hne c.1 c.2) Meets hstep ⟨initial, hinitial⟩
  refine ⟨U, hinit, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, hUd⟩ := hreq (Sum.inl c)
    rcases hd with hsub | hsub
    · exact hmono d.1 c hsub d.2
    · have hn : (support c)ᶜ ∈ U := Filter.mem_of_superset hUd hsub
      exact (Ultrafilter.compl_mem_iff_notMem.mp hn hc).elim
  · intro r
    obtain ⟨c, hc, hUc⟩ := hreq (Sum.inr r)
    exact ⟨c.1, c.2, hc, hUc⟩

end Pigeonhole_Principle
