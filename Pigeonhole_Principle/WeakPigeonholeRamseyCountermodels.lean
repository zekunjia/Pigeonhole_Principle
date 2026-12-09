module

public import Pigeonhole_Principle.LowerBaseModel
public import Pigeonhole_Principle.HigherArityCounterexamples
public import Pigeonhole_Principle.UncodedCounterexamples
public import Pigeonhole_Principle.GeneralizedPigeonhole
public import Pigeonhole_Principle.UnaryRamseyFromWPHP
public import Pigeonhole_Principle.GroundGraphSystemResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

theorem injection_partition_properties {n : ℕ} {M : Type*} [ExpArith M]
    (γ : FOFormula 4) (hγ : γ.IsPi n) (hI : ModelsFirstOrderISigma n M)
    (s d : M) (hs : 2 ≤ s)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    let hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    let P := SourcePartition.partition γ hγ hI0 s d hs
    P.Total ∧ P.WidthAtMost (exp2 d) ∧
      P.system.Concentrated ∧ P.system.RowConcentrated := by
  dsimp only
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact ⟨SourcePartition.partition_total γ hγ hI0 s d hs hG,
    SourcePartition.widthAtMost γ hγ hI hI0 s d hs hG,
    SourcePartition.concentrated γ hγ hI hI0 s d hG,
    SourcePartition.rowConcentrated γ hγ hI hI0 s d hG⟩

theorem exists_weakPigeonhole_ramsey_countermodel (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (arith : ExpArith K),
      let _ : ExpArith K := arith
      Countable K ∧ ModelsFirstOrderISigma n K ∧ ModelsWPHP (n + 1) K ∧
        ModelsGPHP (n + 1) K ∧ ModelsFRT 1 (n + 1) K ∧
        (∀ r : ℕ, 2 ≤ r → ∀ k : K, 2 ≤ k →
          ¬ ModelsFRTFixedColors r (n + 1) K k) ∧
        ∃ d : K, (∀ j : ℕ, (j : K) < d) ∧
          ∃ θ : FOFormula 4, θ.IsSigma (n + 1) ∧
            PairCounterexample θ (lowerBaseLength d) ∧
            (∀ j : ℕ, (j : K) < lowerBaseLength d) ∧
            ∀ b : K, erTwoTwo (lowerBaseLength d) ≤ b →
              ∃ p : K, PairFormulaColoring θ ![p] b ∧
                PairFormulaTransitive θ ![p] b ∧
                (∀ H i : K, i < 2 →
                  ¬ PairFormulaHomogeneousMask θ ![p] (lowerBaseLength d) b H i) ∧
                ∀ C : K, ¬ ∀ x y : K, x < y → y < b →
                  FOHolds θ ![p, x, y, pairColor C x y] := by
  obtain ⟨K, arith, hK⟩ := exists_weakPigeonhole_without_pairRamsey n hn
  let _ : ExpArith K := arith
  obtain ⟨hc, hI, hW, _hnot, d, hd, θ, hθ, hcounter⟩ := hK
  have hI0 : ModelsISigma 0 K ∅ := (modelsFirstOrderISigma_iff 0 K).mp hI.zero
  have ha : 1 ≤ lowerBaseLength d := by
    simpa only [Nat.cast_one] using le_of_lt (lowerBaseLength_nonstandard hd 1)
  exact ⟨K, arith, hc, hI, hW, modelsGPHP_of_wphp hW,
    modelsFRT_one_of_wphp hI hW,
    fun _ hr _ hk ↦ hcounter.not_modelsFRTFixedColors hθ hI0 hr hk,
    d, hd, θ, hθ, hcounter, lowerBaseLength_nonstandard hd,
    fun _ hb ↦ hcounter.exists_uncoded hI0 ha hb⟩

/-- In one countable model of IΣₙ with weak pigeonhole for Σₙ₊₁ formulas, finite Ramsey fails
for Σₙ₊₁ colorings of every standard arity r ≥ 2 and every number of colors k ≥ 2 in the
model. -/
theorem exists_weakPigeonhole_without_higherRamsey (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (arith : ExpArith K),
      let _ : ExpArith K := arith
      Countable K ∧ ModelsFirstOrderISigma n K ∧ ModelsWPHP (n + 1) K ∧
        ∀ r : ℕ, 2 ≤ r → ∀ k : K, 2 ≤ k →
          ¬ ModelsFRTFixedColors r (n + 1) K k := by
  obtain ⟨K, arith, hc, hI, hW, _hG, _hF, hnot, _hrest⟩ := exists_weakPigeonhole_ramsey_countermodel n hn
  exact ⟨K, arith, hc, hI, hW, hnot⟩

theorem exists_unaryRamsey_without_higherRamsey (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (arith : ExpArith K),
      let _ : ExpArith K := arith
      Countable K ∧ ModelsFirstOrderISigma n K ∧ ModelsWPHP (n + 1) K ∧
        ModelsGPHP (n + 1) K ∧ ModelsFRT 1 (n + 1) K ∧
        ∀ r : ℕ, 2 ≤ r → ∀ k : K, 2 ≤ k →
          ¬ ModelsFRTFixedColors r (n + 1) K k := by
  obtain ⟨K, arith, hc, hI, hW, hG, hF, hnot, _hrest⟩ := exists_weakPigeonhole_ramsey_countermodel n hn
  exact ⟨K, arith, hc, hI, hW, hG, hF, hnot⟩

theorem exists_uncoded_transitive_pair_coloring (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (arith : ExpArith K),
      let _ : ExpArith K := arith
      Countable K ∧ ModelsFirstOrderISigma n K ∧ ModelsWPHP (n + 1) K ∧
        ∃ d : K, (∀ j : ℕ, (j : K) < d) ∧
          ∃ θ : FOFormula 4, θ.IsSigma (n + 1) ∧
            PairCounterexample θ (lowerBaseLength d) ∧
            (∀ j : ℕ, (j : K) < lowerBaseLength d) ∧
            ∀ b : K, erTwoTwo (lowerBaseLength d) ≤ b →
              ∃ p : K, PairFormulaColoring θ ![p] b ∧
                PairFormulaTransitive θ ![p] b ∧
                (∀ H i : K, i < 2 →
                  ¬ PairFormulaHomogeneousMask θ ![p] (lowerBaseLength d) b H i) ∧
                ∀ C : K, ¬ ∀ x y : K, x < y → y < b →
                  FOHolds θ ![p, x, y, pairColor C x y] := by
  obtain ⟨K, arith, hc, hI, hW, _hG, _hF, _hnot, hrest⟩ := exists_weakPigeonhole_ramsey_countermodel n hn
  exact ⟨K, arith, hc, hI, hW, hrest⟩

end Pigeonhole_Principle
