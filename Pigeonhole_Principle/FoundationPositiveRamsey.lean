module

public import Pigeonhole_Principle.FoundationCompletenessBridge
public import Pigeonhole_Principle.QuantitativeRamseySentenceSyntax
public import Pigeonhole_Principle.TheoryNonprovability

@[expose] public section

namespace Pigeonhole_Principle.FoundationBridge

open FirstOrderProof

/-- For positive n and each positive standard arity r, IΣₙ proves finite Ramsey for
Σₙ-definable colorings of r-element sets. -/
theorem induction_proves_finiteRamsey {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n) :
    CalculusProvesTheory (ISigmaTheory n) (RamseyTheory.{0} r n) := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ Or.inl h)
  intro M _ hM
  have hI : ModelsFirstOrderISigma n M := (modelsISigmaTheory_iff n M).mp hM
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact (modelsRamseyTheory_iff hI0 r n).mpr (finiteRamsey_erdosRado hr hn hI)

/-- IΣₙ proves the Erdős–Rado bound for coded homogeneous sets in Σₙ-definable colorings of
r-element sets. -/
theorem induction_proves_erdosRado_bound {r n p : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma n) :
    CalculusProvable (ISigmaTheory n)
      (RamseySentences.boundSentence θ (erdosRadoBoundFunction.{0} r)) := by
  apply calculusProvable_of_semantic (fun _ h ↦ Or.inl h)
  intro M _ hM
  have hI : ModelsFirstOrderISigma n M := (modelsISigmaTheory_iff n M).mp hM
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  apply (RamseySentences.holds_boundSentence hI0 θ _).mpr
  intro a k hk v hcolor
  simp only [eval_erdosRadoBoundFunction, Matrix.cons_val_zero, Matrix.cons_val_one] at hcolor ⊢
  exact finiteRamsey_erdosRado_sequence_bound hr hn hI θ hθ a k hk v hcolor

theorem append_pair {M : Type*} {p : ℕ} (v : Fin p → M) (x : Fin 2 → M) :
    Fin.append v x = Fin.snoc (Fin.snoc v (x 0)) (x 1) := by
  ext j
  cases j using Fin.addCases with
  | left j =>
      rw [Fin.append_left]
      change v j = Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v (x 0)) (x 1) j.castSucc.castSucc
      simp only [Fin.snoc_castSucc]
  | right j =>
      rw [Fin.append_right]
      fin_cases j
      · change x 0 = Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v (x 0)) (x 1) (Fin.last p).castSucc
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · change x 1 = Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v (x 0)) (x 1) (Fin.last (p + 1))
        simp only [Fin.snoc_last]

theorem pairColoring_of_formulaColoring {M : Type*} [ExpArith M] {p : ℕ}
    {θ : FOFormula (p + 3)} {v : Fin p → M} {b : M}
    (h : FormulaColoring (r := 2) θ v b 2) : PairFormulaColoring θ v b := by
  intro x y hxy hy
  have hm : StrictMono (![x, y] : Fin 2 → M) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    exact hxy
  have hb : ∀ j : Fin 2, ![x, y] j < b := by
    intro j
    fin_cases j
    · exact hxy.trans hy
    · exact hy
  simpa only [append_pair, Matrix.cons_val_zero, Matrix.cons_val_one] using h ![x, y] hm hb

theorem formulaHomogeneous_of_pairHomogeneous {M : Type*} [ExpArith M] {p : ℕ}
    {θ : FOFormula (p + 3)} {v : Fin p → M} {a b c i : M}
    (h : PairFormulaHomogeneousSequence θ v a b c i) :
    FormulaHomogeneousSequence (r := 2) θ v a b c i := by
  obtain ⟨hc, hb, hm, hh⟩ := h
  refine ⟨hc, hb, hm, fun j hj hja ↦ ?_⟩
  simpa only [append_pair] using hh (j 0) (j 1) (hj (by decide)) (hja 1)

/-- IΣₙ proves the binomial upper bound for two-colorings of pairs defined by Σₙ formulas. -/
theorem induction_proves_binomial_pair_bound {n p : ℕ} (hn : 1 ≤ n)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma n) :
    CalculusProvable (ISigmaTheory n)
      (RamseySentences.fixedBoundSentence θ binomialPairBoundFunction.{0} 2) := by
  apply calculusProvable_of_semantic (fun _ h ↦ Or.inl h)
  intro M _ hM
  have hI : ModelsFirstOrderISigma n M := (modelsISigmaTheory_iff n M).mp hM
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  apply (RamseySentences.holds_fixedBoundSentence hI0 θ _ 2).mpr
  intro a v hcolor
  simp only [eval_binomialPairBoundFunction, Matrix.cons_val_zero, Nat.cast_ofNat] at hcolor ⊢
  obtain ⟨c, i, hi, hh⟩ := finiteRamsey_pairs_binomial_sequence_bound hn hI θ hθ a v
    (pairColoring_of_formulaColoring hcolor)
  exact ⟨c, i, hi, formulaHomogeneous_of_pairHomogeneous hh⟩

end Pigeonhole_Principle.FoundationBridge
