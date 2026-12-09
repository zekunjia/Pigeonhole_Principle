module

public import Pigeonhole_Principle.NonstandardArithmetic
public import Pigeonhole_Principle.UniversalArithmeticBase
public import Pigeonhole_Principle.SkolemPresentationTransfer
public import Pigeonhole_Principle.DefinableHullInjection
public import Pigeonhole_Principle.GroundInjectionConsequences

@[expose] public section

namespace Pigeonhole_Principle

theorem exists_countable_model_with_definable_bounded_injection (n : ℕ) (hn : 0 < n) :
    ∃ (M : Type) (arith : ExpArith M),
      let _ : ExpArith M := arith
      Countable M ∧ ModelsFirstOrderISigma n M ∧
        ∃ d : M, (∀ k : ℕ, (k : M) < d) ∧
          ∃ γ : FOFormula 4, γ.IsPi n ∧
            GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d := by
  obtain ⟨N, arith, hN⟩ := exists_countable_nonstandard_arithmetic
  let _ : ExpArith N := arith
  obtain ⟨e, he, _hCount, hInd, d, hd⟩ := hN
  obtain ⟨U⟩ := exists_universalPiFormula n hn
  let S : SkolemPresentation n N := U.skolemPresentationNat.of_elementary_nat he
  have hI : ModelsFirstOrderISigma n N := hInd n
  have hI0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hI.zero
  refine ⟨DefinableHull S hI0 d, inferInstance, inferInstance,
    DefinableHull.modelsFirstOrderISigma S hI0 d hI,
    DefinableHull.parameter S hI0 d,
    DefinableHull.parameter_nonstandard S hI0 d hd, ?_⟩
  exact DefinableHull.exists_injectionMatrix S hI0 d hI hd

theorem exists_countable_model_with_injective_bounded_function (n : ℕ) (hn : 0 < n) :
    ∃ (M : Type) (arith : ExpArith M),
      let _ : ExpArith M := arith
      Countable M ∧ ModelsFirstOrderISigma n M ∧
        ∃ (d : M) (γ : FOFormula 4) (f : M → M),
          (∀ k : ℕ, (k : M) < d) ∧ γ.IsPi n ∧ Function.Injective f ∧
          (∀ x, f x < d) ∧
          ∀ x y, f x = y ↔ ∃ w : M, FOHolds γ ![d, x, y, w] := by
  obtain ⟨M, arith, hM⟩ := exists_countable_model_with_definable_bounded_injection n hn
  let _ : ExpArith M := arith
  obtain ⟨hCount, hI, d, hd, γ, hγ, hG⟩ := hM
  obtain ⟨f, hf, hbound, hgraph⟩ := hG.exists_function
  exact ⟨M, arith, hCount, hI, d, γ, f, hd, hγ, hf, hbound,
    fun x y ↦ (hgraph x y).symm⟩

theorem exists_countable_isigma_not_wphp (n : ℕ) (hn : 0 < n) :
    ∃ (M : Type) (arith : ExpArith M),
      let _ : ExpArith M := arith
      Countable M ∧ ModelsFirstOrderISigma n M ∧ ¬ ModelsWPHP (n + 1) M := by
  obtain ⟨M, arith, hM⟩ := exists_countable_model_with_definable_bounded_injection n hn
  let _ : ExpArith M := arith
  obtain ⟨hCount, hI, d, hd, γ, hγ, hG⟩ := hM
  have hdpos : 0 < d := by simpa only [Nat.cast_zero] using hd 0
  exact ⟨M, arith, hCount, hI, hG.not_modelsWPHP hγ hdpos⟩

end Pigeonhole_Principle
