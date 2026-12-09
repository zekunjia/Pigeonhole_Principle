module

public import Pigeonhole_Principle.GroundTripleHullSeed
public import Pigeonhole_Principle.GroundTripleRunFormula
public import Pigeonhole_Principle.NonstandardArithmetic
public import Pigeonhole_Principle.UniversalArithmeticBase

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

theorem exists_ground_robust_seed (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : Type) (_ : ExpArith A) (_ : Countable A) (hA : ModelsFirstOrderISigma n A)
      (c e₀ δ : A), (∀ m : ℕ, (m : A) < δ) ∧
      ∃ (κ : FOFormula 4) (hκ : κ.IsPi n),
        (∀ (N : Type) [ExpArith N], ModelsFirstOrderISigma n N →
          ∀ p : N, ColorFunctional κ p) ∧
        ∀ E : A, RobustIn (hA.mono hn) id δ (queryWitnessFormula.{0} κ hκ)
          (mPair (mPair c e₀) E) := by
  obtain ⟨M, arith, hM⟩ := exists_countable_nonstandard_arithmetic
  let _ : ExpArith M := arith
  obtain ⟨j, hj, _hCount, hInd, e₀, he₀⟩ := hM
  have hI : ModelsFirstOrderISigma (n + 1) M := hInd (n + 1)
  have hIn : ModelsFirstOrderISigma n M := hInd n
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hIn.zero
  obtain ⟨U⟩ := exists_universalPiFormula n hn
  let S : SkolemPresentation n M := U.skolemPresentationNat.of_elementary_nat hj
  obtain ⟨C, hC, hCiff⟩ := exists_skolemRequestCandidate.{0} S.graph S.graph_sigma
  obtain ⟨κ, hκ, hκspec⟩ := exists_runColorMatrix.{0} hn C hC
  let c : M := ramseyBound 3 (e₀ + 1) (3 * e₀) + e₀
  have hRamsey : ramseyBound 3 (e₀ + 1) (3 * e₀) ≤ c := le_self_add
  let a : M := mPair c e₀
  let A := DefinableHull S hI0 a
  let hA : ModelsFirstOrderISigma n A := DefinableHull.modelsFirstOrderISigma S hI0 a hIn
  have hA0 : ModelsISigma 0 A ∅ := (modelsFirstOrderISigma_iff 0 A).mp hA.zero
  let aA : A := DefinableHull.parameter S hI0 a
  let cA : A := mUnpair1 aA
  let eA : A := mUnpair2 aA
  let δ : A := 4 * eA
  let v : A → M := DefinableHull.val S hI0 a
  have hv : IsSigmaElementary (n + 1) v := DefinableHull.val_isSigmaElementary S hI0 a
  have heA : v eA = e₀ :=
    (hv.map_mUnpair2 hA0 hI0 aA).trans (mUnpair2_mPair hI0 c e₀)
  have hδ : ∀ m : ℕ, (m : A) < δ := by
    intro m
    apply (hv.lt_iff (m : A) δ).mpr
    change (m : M) < 4 * v eA
    rw [heA]
    apply (he₀ m).trans_le
    calc e₀ = 1 * e₀ := (one_mul e₀).symm
      _ ≤ 4 * e₀ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have hpair : mPair cA eA = aA := mPair_mUnpair hA0 aA
  refine ⟨A, inferInstance, inferInstance, hA, cA, eA, δ, hδ, κ, hκ,
    fun N _ hN ↦ (hκspec N hN).2.2, fun E ↦ ?_⟩
  rw [hpair]
  exact definableHull_robust_queries hn hI S hI0 c e₀ he₀ hRamsey C hC
    (hCiff M hI0) κ hκ (hκspec M hIn).2.1 E

end Pigeonhole_Principle.GroundTriples
