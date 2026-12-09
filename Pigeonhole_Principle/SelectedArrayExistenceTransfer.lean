module

public import Pigeonhole_Principle.ArrayWitnessTransfer
public import Pigeonhole_Principle.UniformPiPredicateConjunctions

@[expose] public section

namespace Pigeonhole_Principle

universe u

theorem exists_selectedArrayWitnessFormula {n : ℕ} (Φ : FOFormula 3) (hΦ : Φ.IsPi n) :
    ∃ χ : FOFormula 5, χ.IsSigma (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M)
        (p h L l A : M),
        FOHolds χ ![p, h, L, l, A] ↔ ∃ W Z : M,
          Selection h L W l ∧ ArrayWitnessList Φ p h L W A Z := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_arrayWitnessListFormula.{u} Φ hΦ
  let P : UniformPiPredicate.{u} n 7 :=
    ((UniformPiPredicate.of_formula ψ hψ).rename ![0, 1, 2, 5, 4, 6]).andBounded
      (PairProductSyntax.selection.comp ![.var 1, .var 2, .var 5, .var 3])
  refine ⟨P.formula.ex.ex, .ex (.ex (.of_isPi P.isPi)), fun M _ hI p h L l A ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  simp only [FOHolds, L2Formula.holds_ex]
  change (∃ W Z : M, FOHolds P.formula (Fin.snoc (Fin.snoc ![p, h, L, l, A] W) Z)) ↔ _
  apply exists_congr
  intro W
  apply exists_congr
  intro Z
  rw [P.holds_iff hI]
  simp only [P, UniformPiPredicate.eval_andBounded, UniformPiPredicate.eval_rename,
    UniformPiPredicate.eval_of_formula, UniformBoundedPredicate.eval_comp]
  have hv₁ : Fin.snoc (Fin.snoc ![p, h, L, l, A] W) Z ∘ ![(0 : Fin 7), 1, 2, 5, 4, 6] =
      ![p, h, L, W, A, Z] := by
    ext j
    fin_cases j <;> rfl
  have hv₂ : (fun j ↦ (![UniformBoundedFunction.var 1, .var 2, .var 5, .var 3] j).eval
      (Fin.snoc (Fin.snoc ![p, h, L, l, A] W) Z)) = ![h, L, W, l] := by
    ext j
    fin_cases j <;> rfl
  rw [hv₁, hv₂]
  change (FOHolds ψ ![p, h, L, W, A, Z] ∧
    PairProductSyntax.selection.eval ![h, L, W, l]) ↔ _
  rw [hψiff M hI0, ← PairProductSyntax.selection.holds_iff hI0,
    PairProductSyntax.selection_iff hI0]
  exact and_comm

variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem IsSigmaElementary.selectedArrayWitness_iff {n : ℕ} {e : M → N}
    (he : IsSigmaElementary (n + 1) e)
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N)
    (Φ : FOFormula 3) (hΦ : Φ.IsPi n) (p h L l A : M) :
    (∃ W Z : M, Selection h L W l ∧ ArrayWitnessList Φ p h L W A Z) ↔
      ∃ W Z : N, Selection (e h) (e L) W (e l) ∧
        ArrayWitnessList Φ (e p) (e h) (e L) W (e A) Z := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_selectedArrayWitnessFormula.{u} Φ hΦ
  have hv : e ∘ ![p, h, L, l, A] = ![e p, e h, e L, e l, e A] := by
    ext j
    fin_cases j <;> rfl
  have ht := he.sigma hχ ![p, h, L, l, A]
  rw [hv, hχiff M hM, hχiff N hN] at ht
  exact ht

theorem IsSigmaElementary.robustWidths_standard_map {k : ℕ} {e : M → N}
    (he : IsSigmaElementary k e) (hk : 1 ≤ k)
    (hM1 : ModelsFirstOrderISigma 1 M) (hN1 : ModelsFirstOrderISigma 1 N)
    (δ L l : M) (h : ℕ) (hw : RobustWidths hM1 δ (h : M) L l) :
    RobustWidths hN1 (e δ) (h : N) (e L) (e l) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM1.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN1.zero
  intro j hj
  obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
  have ht := hw (i.val : M) (ExpArith.natCast_strictMono i.isLt)
  have htwo : e (2 : M) = (2 : N) := by simpa using he.map_natCast 2
  have hlow := he.strictMono.monotone ht.1
  have hhigh := he.strictMono.monotone ht.2
  rw [htwo, he.map_rowAt hM0 hN0, he.map_natCast] at hlow
  rw [IsSigmaElementary.map_towerM (he.mono hk) hM1 hN1,
    he.map_rowAt hM0 hN0, he.map_rowAt hM0 hN0, he.map_natCast] at hhigh
  exact ⟨hlow, hhigh⟩

end Pigeonhole_Principle
