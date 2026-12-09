module

public import Pigeonhole_Principle.OrdinaryRamseySchemes
public import Pigeonhole_Principle.ErdosRadoResults
public import Pigeonhole_Principle.PairsVersusTriples

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder
attribute [local instance] reduct

variable {M : Type*} [ExpArith M]

theorem ordinary_erdosRado_sequence_bound {r n p : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : ArithmeticSemiformula (Fin p) (r + 1)) (hθ : ordinaryBlockHierarchy true n θ)
    (a k : M) (hk : 0 < k) (v : Fin p → M)
    (hcolor : OrdinaryFormulaColoring θ v (erdosRadoBound r a k) k) :
    ∃ c : M, ∃ i < k,
      OrdinaryFormulaHomogeneousSequence θ v a (erdosRadoBound r a k) c i := by
  obtain ⟨ψ, hψ, heψ⟩ := exists_ramsey_translation θ hθ
  have hc : FormulaColoring ψ v (erdosRadoBound r a k) k := by
    intro x hx hxb
    obtain ⟨i, hi, huniq⟩ := hcolor x hx hxb
    refine ⟨i, ⟨hi.1, (heψ M v x i).mpr hi.2⟩, ?_⟩
    intro j hj
    exact huniq j ⟨hj.1, (heψ M v x j).mp hj.2⟩
  obtain ⟨c, i, hik, hi⟩ := finiteRamsey_erdosRado_sequence_bound hr hn hI ψ hψ a k hk v hc
  exact ⟨c, i, hik, hi.1, hi.2.1, hi.2.2.1, fun j hj hja ↦
    (heψ M v (fun t ↦ ExpArith.seqAt (erdosRadoBound r a k) c (j t)) i).mp
      (hi.2.2.2 j hj hja)⟩

/-- A countable model of IΣₙ satisfies finite Ramsey for Σₙ₊₁ colorings of pairs with any
number of colors in the model, while finite Ramsey fails for Σₙ₊₁ two-colorings of
triples. -/
theorem exists_pairRamsey_without_tripleRamsey_ordinary (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : Type) (_ : ExpArith N) (_ : Countable N),
      N↓[ℒₒᵣ] ⊧* Arithmetic.ISigma n ∧
      ModelsOrdinaryFRT 2 (n + 1) N ∧ ¬ ModelsOrdinaryFRTFixedColors 3 (n + 1) N 2 := by
  obtain ⟨N, hArith, hCount, hI, hPairs, hTriples⟩ := Pigeonhole_Principle.exists_pairRamsey_without_tripleRamsey n hn
  let : ExpArith N := hArith
  let : Countable N := hCount
  have hI1 : ModelsFirstOrderISigma 1 N := hI.mono hn
  refine ⟨N, hArith, hCount, reduct_modelsISigma hI,
    modelsOrdinaryFRT_of_modelsFRT hPairs, ?_⟩
  intro h
  exact hTriples (modelsFRTFixedColors_of_modelsOrdinaryFRTFixedColors hI1
    (Nat.succ_pos n) h)

end Pigeonhole_Principle.OrdinaryArithmetic
