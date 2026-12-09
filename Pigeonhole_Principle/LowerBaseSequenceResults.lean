module

public import Pigeonhole_Principle.WeakPigeonholeRamseyCountermodels

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem PairCounterexample.sequence {θ : FOFormula 4} {a : M}
    (h : PairCounterexample θ a) (hI0 : ModelsISigma 0 M ∅) :
    ∀ b : M, ∃ p : M,
      PairFormulaColoring θ ![p] b ∧ PairFormulaTransitive θ ![p] b ∧
        ∀ c i : M, i < 2 → ¬ PairFormulaHomogeneousSequence θ ![p] a b c i := by
  intro b
  obtain ⟨p, hc, ht, hno⟩ := h b
  refine ⟨p, hc, ht, fun c i hi hs ↦ ?_⟩
  obtain ⟨H, hH⟩ := hs.exists_mask hI0
  exact hno H i hi hH

/-- A countable model of IΣₙ satisfies weak pigeonhole for Σₙ₊₁ formulas. On every initial
segment, one fixed formula with a suitable parameter defines a transitive two-coloring of
pairs with no coded homogeneous set of a fixed size. -/
theorem exists_weakPigeonhole_without_pairRamsey_fixed_sequence (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (arith : ExpArith K),
      let _ : ExpArith K := arith
      Countable K ∧ ModelsFirstOrderISigma n K ∧ ModelsWPHP (n + 1) K ∧
        ¬ ModelsFRTTwoPairsSequence (n + 1) K ∧
        ∃ d : K, (∀ j : ℕ, (j : K) < d) ∧
          ∃ θ : FOFormula 4, θ.IsSigma (n + 1) ∧
            ∀ b : K, ∃ p : K,
              PairFormulaColoring θ ![p] b ∧ PairFormulaTransitive θ ![p] b ∧
                ∀ c i : K, i < 2 →
                  ¬ PairFormulaHomogeneousSequence θ ![p]
                    (subM (exp2 (d + 1)) 1) b c i := by
  obtain ⟨K, arith, hK⟩ := exists_weakPigeonhole_without_pairRamsey n hn
  let _ : ExpArith K := arith
  obtain ⟨hc, hI, hW, hnot, d, hd, θ, hθ, hcounter⟩ := hK
  have hI0 : ModelsISigma 0 K ∅ := (modelsFirstOrderISigma_iff 0 K).mp hI.zero
  exact ⟨K, arith, hc, hI, hW,
    fun hF ↦ hnot ((modelsFRTTwoPairs_iff_sequence hI0 (n + 1)).mpr hF),
    d, hd, θ, hθ, hcounter.sequence hI0⟩

end Pigeonhole_Principle
