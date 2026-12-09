module

public import Pigeonhole_Principle.FirstOrderDefinableFunctions
public import Pigeonhole_Principle.CountableRefinementUltrafilter
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u v

variable {M : Type u} [ExpArith M]

structure UnboundedDefinableSet (M : Type u) [ExpArith M] where
  support : Set M
  definable : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ support)
  unbounded : ∀ z : M, ∃ x > z, x ∈ support

namespace UnboundedDefinableSet

def univ : UnboundedDefinableSet M where
  support := Set.univ
  definable := .truth
  unbounded z := ⟨z + 1, ExpArith.lt_add_one z, Set.mem_univ _⟩

def above (C : UnboundedDefinableSet M) (a : M) : UnboundedDefinableSet M where
  support := {x | x ∈ C.support ∧ a < x}
  definable := C.definable.and (.of_delta0 ((Delta0Function.const a).lt (.var 0)))
  unbounded z := by
    obtain ⟨x, hx, hCx⟩ := C.unbounded (a + z)
    exact ⟨x, lt_of_le_of_lt le_add_self hx, hCx, lt_of_le_of_lt le_self_add hx⟩

theorem refine_function (hPA : ModelsFirstOrderPA M) (C : UnboundedDefinableSet M)
    (f : M → M) (hf : FirstOrderFunction (fun v : Fin 1 → M ↦ f (v 0))) (a : M) :
    ∃ D : UnboundedDefinableSet M, D.support ⊆ C.support ∧
      ((∀ x ∈ D.support, a ≤ f x) ∨ ∃ b < a, ∀ x ∈ D.support, f x = b) := by
  classical
  by_cases hsmall : ∀ z : M, ∃ x > z, x ∈ C.support ∧ f x < a
  · have hp : FirstOrderDefinable (fun v : Fin 2 → M ↦ v 0 ∈ C.support) :=
      C.definable.reindex ![0]
    have hg : FirstOrderDefinable (fun v : Fin 2 → M ↦ f (v 0) = v 1) := hf
    obtain ⟨b, hb, hcofinal⟩ := (hp.and hg).regularity hPA a (by
      intro z
      obtain ⟨x, hx, hCx, hfx⟩ := hsmall z
      exact ⟨x, hx, f x, hfx, hCx, rfl⟩)
    have heq : FirstOrderDefinable (fun v : Fin 1 → M ↦ f (v 0) = b) :=
      hg.comp ![fun v : Fin 1 → M ↦ v 0, fun _ ↦ b]
        (by intro j; fin_cases j; exact .var 0; exact .const b)
    let D : UnboundedDefinableSet M := {
      support := {x | x ∈ C.support ∧ f x = b}
      definable := C.definable.and heq
      unbounded := hcofinal }
    exact ⟨D, fun _ hx ↦ hx.1, Or.inr ⟨b, hb, fun _ hx ↦ hx.2⟩⟩
  · push Not at hsmall
    obtain ⟨z, hz⟩ := hsmall
    refine ⟨C.above z, fun _ hx ↦ hx.1, Or.inl ?_⟩
    intro x hx
    exact hz x hx.2 hx.1

end UnboundedDefinableSet

theorem exists_complete_cofinal_ultrafilter [Countable M]
    {ι : Type v} [Countable ι] (hPA : ModelsFirstOrderPA M) (f : ι → M → M)
    (hf : ∀ i, FirstOrderFunction (fun v : Fin 1 → M ↦ f i (v 0))) :
    ∃ U : Ultrafilter M, (U : Filter M) ≤ Filter.atTop ∧
      ∀ i a, (∀ᶠ x in (U : Filter M), f i x < a) →
        ∃ b < a, ∀ᶠ x in (U : Filter M), f i x = b := by
  classical
  let Req := M ⊕ (ι × M)
  let Good : Req → UnboundedDefinableSet M → Prop := fun r C ↦ match r with
    | Sum.inl a => ∀ x ∈ C.support, a < x
    | Sum.inr (i, a) =>
      (∀ x ∈ C.support, a ≤ f i x) ∨ ∃ b < a, ∀ x ∈ C.support, f i x = b
  have hstep (C : UnboundedDefinableSet M) (r : Req) :
      ∃ D : UnboundedDefinableSet M, D.support ⊆ C.support ∧ Good r D := by
    rcases r with a | ⟨i, a⟩
    · exact ⟨C.above a, fun _ hx ↦ hx.1, fun _ hx ↦ hx.2⟩
    · exact C.refine_function hPA (f i) (hf i) a
  obtain ⟨U, _hinit, hgood⟩ := exists_ultrafilter_of_countable_refinements
    UnboundedDefinableSet.support (fun C ↦ by
      obtain ⟨x, _hx, hCx⟩ := C.unbounded 0
      exact ⟨x, hCx⟩) Good hstep (UnboundedDefinableSet.univ (M := M))
  refine ⟨U, ?_, ?_⟩
  · intro S hS
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hS
    obtain ⟨C, hC, hCU⟩ := hgood (Sum.inl a)
    exact Filter.mem_of_superset hCU (fun x hx ↦ ha x (hC x hx).le)
  · intro i a hsmall
    obtain ⟨C, hC, hCU⟩ := hgood (Sum.inr (i, a))
    rcases hC with hlarge | ⟨b, hb, hconstant⟩
    · obtain ⟨x, hCx, hx⟩ := (Filter.Eventually.and hCU hsmall).exists
      exact (not_lt_of_ge (hlarge x hCx) hx).elim
    · exact ⟨b, hb, Filter.mem_of_superset hCU hconstant⟩

end Pigeonhole_Principle
