module

public import Pigeonhole_Principle.OrdinaryPigeonholeSchemes
public import Pigeonhole_Principle.WeakPigeonholeRamseyCountermodels

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder
attribute [local instance] reduct

/-- In one countable model of IΣₙ with weak pigeonhole for Σₙ₊₁ formulas, finite Ramsey fails
for Σₙ₊₁ colorings of every standard arity r ≥ 2 and every number of colors k ≥ 2 in the
model. -/
theorem exists_weakPigeonhole_without_higherRamsey_ordinary (n : ℕ) (hn : 1 ≤ n) :
    ∃ (M : Type) (_ : ExpArith M) (_ : Countable M),
      M↓[ℒₒᵣ] ⊧* Arithmetic.ISigma n ∧ ModelsOrdinaryWPHP (n + 1) M ∧
        ∀ r : ℕ, 2 ≤ r → ∀ k : M, 2 ≤ k →
          ¬ ModelsOrdinaryFRTFixedColors r (n + 1) M k := by
  obtain ⟨M, hArith, hCount, hI, hW, hnot⟩ := Pigeonhole_Principle.exists_weakPigeonhole_without_higherRamsey n hn
  let : ExpArith M := hArith
  let : Countable M := hCount
  refine ⟨M, hArith, hCount, reduct_modelsISigma hI,
    modelsOrdinaryWPHP_of_modelsWPHP hW, ?_⟩
  intro r hr k hk h
  exact hnot r hr k hk
    (modelsFRTFixedColors_of_modelsOrdinaryFRTFixedColors (hI.mono hn) (Nat.succ_pos n) h)

theorem exists_unaryRamsey_without_higherRamsey_ordinary (n : ℕ) (hn : 1 ≤ n) :
    ∃ (M : Type) (_ : ExpArith M) (_ : Countable M),
      M↓[ℒₒᵣ] ⊧* Arithmetic.ISigma n ∧ ModelsOrdinaryWPHP (n + 1) M ∧
        ModelsOrdinaryGPHP (n + 1) M ∧ ModelsOrdinaryFRT 1 (n + 1) M ∧
        ∀ r : ℕ, 2 ≤ r → ∀ k : M, 2 ≤ k →
          ¬ ModelsOrdinaryFRTFixedColors r (n + 1) M k := by
  obtain ⟨M, hArith, hCount, hI, hW, hG, hF, hnot⟩ := Pigeonhole_Principle.exists_unaryRamsey_without_higherRamsey n hn
  let : ExpArith M := hArith
  let : Countable M := hCount
  refine ⟨M, hArith, hCount, reduct_modelsISigma hI,
    modelsOrdinaryWPHP_of_modelsWPHP hW, modelsOrdinaryGPHP_of_modelsGPHP hG,
    modelsOrdinaryFRT_of_modelsFRT hF, ?_⟩
  intro r hr k hk h
  exact hnot r hr k hk
    (modelsFRTFixedColors_of_modelsOrdinaryFRTFixedColors (hI.mono hn) (Nat.succ_pos n) h)

end Pigeonhole_Principle.OrdinaryArithmetic
