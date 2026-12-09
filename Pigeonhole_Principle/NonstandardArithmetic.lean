module

public import Pigeonhole_Principle.ElementaryExtensionResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

theorem exists_countable_nonstandard_arithmetic :
    ∃ (N : Type) (arith : ExpArith N),
      let _ : ExpArith N := arith
      ∃ e : ℕ → N, IsFirstOrderElementary e ∧ Countable N ∧
        (∀ n : ℕ, ModelsFirstOrderISigma n N) ∧
        ∃ d : N, ∀ k : ℕ, (k : N) < d := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℕ)
  refine ⟨ElementaryExtension.Carrier U, inferInstance,
    ElementaryExtension.embed U, ElementaryExtension.embed_elementary U,
    inferInstance, ?_, ElementaryExtension.diagonal U, ?_⟩
  · intro n
    exact ElementaryExtension.modelsFirstOrderISigma U (modelsFirstOrderISigma_nat n)
  · intro k
    have h := ElementaryExtension.diagonal_above_constants U hU k
    have he : IsFirstOrderElementary (ElementaryExtension.embed U) :=
      ElementaryExtension.embed_elementary U
    have hk : ElementaryExtension.embed U k = (k : ElementaryExtension.Carrier U) := by
      simpa using IsSigmaElementary.map_natCast (he.sigma 0) k
    rwa [hk] at h

end Pigeonhole_Principle
