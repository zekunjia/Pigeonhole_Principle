module

public import Pigeonhole_Principle.GroundTripleSeedExistence
public import Pigeonhole_Principle.RobustTripleCounterexample

@[expose] public section

namespace Pigeonhole_Principle

/-- A countable model of IΣₙ satisfies finite Ramsey for Σₙ₊₁ colorings of pairs. On every
initial segment, one Σₙ₊₁ formula with a suitable parameter two-colors triples with no
coded homogeneous set of a fixed size. -/
theorem exists_pairRamsey_without_tripleRamsey_fixed_formula (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : Type) (_ : ExpArith N) (_ : Countable N),
      ModelsFirstOrderISigma n N ∧ ModelsFRT 2 (n + 1) N ∧
        ¬ ModelsFRTFixedColors 3 (n + 1) N 2 ∧
        ∃ (θ : FOFormula 5), θ.IsSigma (n + 1) ∧ ∃ a : N, ∀ b : N, ∃ p : N,
          FormulaColoring (r := 3) θ ![p] b 2 ∧
            ∀ d i : N, i < 2 → ¬ FormulaHomogeneousSequence (r := 3) θ ![p] a b d i := by
  obtain ⟨A, hArith, hCount, hA, c, e₀, δ, hδ, κ, hκ, hfun, hrob⟩ :=
    GroundTriples.exists_ground_robust_seed n hn
  let : ExpArith A := hArith
  let : Countable A := hCount
  exact GroundTriples.exists_fixed_formula_separation_of_robust_queries hn hA
    c e₀ δ hδ κ hκ hfun hrob

/-- A countable model of IΣₙ satisfies finite Ramsey for Σₙ₊₁ colorings of pairs with any
number of colors in the model, while finite Ramsey fails for Σₙ₊₁ two-colorings of
triples. -/
theorem exists_pairRamsey_without_tripleRamsey (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : Type) (_ : ExpArith N) (_ : Countable N),
      ModelsFirstOrderISigma n N ∧ ModelsFRT 2 (n + 1) N ∧
        ¬ ModelsFRTFixedColors 3 (n + 1) N 2 := by
  obtain ⟨N, hArith, hCount, hI, hPairs, hTriples, _hfixed⟩ :=
    exists_pairRamsey_without_tripleRamsey_fixed_formula n hn
  exact ⟨N, hArith, hCount, hI, hPairs, hTriples⟩

end Pigeonhole_Principle
