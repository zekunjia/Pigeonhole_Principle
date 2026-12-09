module

public import Pigeonhole_Principle.ElementaryExtensionTheory
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace ElementaryExtension

variable {M : Type u} [ExpArith M] (U : Ultrafilter M)

theorem diagonal_above_constants (hU : (U : Filter M) ≤ Filter.atTop) (a : M) :
    embed U a < diagonal U := by
  apply (ofRep_lt_iff U _ _).mpr
  exact ((Filter.eventually_ge_atTop (a + 1)).filter_mono hU).mono
    fun _ hi ↦ lt_of_lt_of_le (ExpArith.lt_add_one a) hi

theorem embed_not_surjective (hU : (U : Filter M) ≤ Filter.atTop) :
    ¬ Function.Surjective (embed U) := by
  intro h
  obtain ⟨a, ha⟩ := h (diagonal U)
  exact (ne_of_lt (diagonal_above_constants U hU a)) ha

end ElementaryExtension

theorem exists_countable_proper_elementary_extension
    {M : Type u} [ExpArith M] [Countable M] {n : ℕ}
    (hM : ModelsFirstOrderISigma n M) :
    ∃ (N : Type u) (arith : ExpArith N),
      let _ : ExpArith N := arith
      ∃ (e : M → N) (_he : IsFirstOrderElementary e),
        Countable N ∧ ModelsFirstOrderISigma n N ∧
          ∃ c : N, ∀ a : M, e a < c := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.atTop : Filter M)
  refine ⟨ElementaryExtension.Carrier U, inferInstance, ElementaryExtension.embed U,
    ElementaryExtension.embed_elementary U, inferInstance,
    ElementaryExtension.modelsFirstOrderISigma U hM,
    ElementaryExtension.diagonal U, ?_⟩
  exact ElementaryExtension.diagonal_above_constants U hU

end Pigeonhole_Principle
