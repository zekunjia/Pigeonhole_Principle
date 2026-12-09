module

public import Pigeonhole_Principle.TripleColorFormula
public import Pigeonhole_Principle.PairRamseyExtensionTheorem

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M]

theorem not_tripleRamsey_of_robust_queries {n : ℕ} (hn : 1 ≤ n)
    (hA : ModelsFirstOrderISigma n A) (hM : ModelsFirstOrderISigma n M)
    (e : A → M) (he : IsSigmaElementary (n + 1) e) (hcof : IsCofinalMap e)
    (c e₀ δ : A) (κ : FOFormula 4) (hκ : κ.IsPi n)
    (hfun : ∀ p : M, ColorFunctional κ p)
    (hrob : ∀ E : A, RobustIn (hM.mono hn) e (e δ) (queryWitnessFormula.{u} κ hκ)
      (e (mPair (mPair c e₀) E))) :
    ¬ ModelsFRTFixedColors 3 (n + 1) M 2 := by
  have hA0 : ModelsISigma 0 A ∅ := (modelsFirstOrderISigma_iff 0 A).mp hA.zero
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  intro hF
  obtain ⟨b, hb⟩ := hF (colorFormula.{u} κ hκ) (colorFormula_isSigma κ hκ) (e c)
  obtain ⟨E, hE⟩ := hcof b
  let p := e (mPair (mPair c e₀) E)
  have hpE : parameterE p = e E := by
    dsimp only [parameterE, p]
    rw [← he.map_mUnpair2 hA0 hM0, mUnpair2_mPair hA0]
  have hpC : parameterC p = e c := by
    dsimp only [parameterC, parameterA, p]
    rw [← he.map_mUnpair1 hA0 hM0, mUnpair1_mPair hA0,
      ← he.map_mUnpair1 hA0 hM0, mUnpair1_mPair hA0]
  have ht : ∀ s : M, ∃ w : M, QueryWitness κ w s p := by
    intro s
    obtain ⟨w, hw⟩ := (hrob E).total s
    exact ⟨w, (queryWitnessFormula_iff hM κ hκ w s p).mp hw⟩
  have hbE : b ≤ parameterE p := hpE.symm ▸ hE
  have hcolor := total_queries_coloring hM κ hκ p b hbE ht (hfun p)
  obtain ⟨d, i, hi, hhom⟩ := hb ![p] hcolor
  apply total_queries_no_homogeneous hM κ hκ p b hbE ht (hfun p) d i hi
  simpa only [hpC] using hhom

theorem exists_separation_of_robust_queries {n : ℕ} (hn : 1 ≤ n) [Countable A]
    (hA : ModelsFirstOrderISigma n A) (c e₀ δ : A) (hδ : ∀ m : ℕ, (m : A) < δ)
    (κ : FOFormula 4) (hκ : κ.IsPi n)
    (hfun : ∀ (N : Type u) [ExpArith N], ModelsFirstOrderISigma n N →
      ∀ p : N, ColorFunctional κ p)
    (hrob : ∀ E : A, RobustIn (hA.mono hn) id δ (queryWitnessFormula.{u} κ hκ)
      (mPair (mPair c e₀) E)) :
    ∃ (N : Type u) (_ : ExpArith N) (_ : Countable N),
      ModelsFirstOrderISigma n N ∧ ModelsFRT 2 (n + 1) N ∧
        ¬ ModelsFRTFixedColors 3 (n + 1) N 2 := by
  obtain ⟨N, hNArith, hNCountable, hN, e, he, hcof, hPairs, hpres⟩ :=
    exists_pair_ramsey_robust_extension hn hA δ hδ
  let : ExpArith N := hNArith
  let : Countable N := hNCountable
  refine ⟨N, hNArith, hNCountable, hN, hPairs, ?_⟩
  apply not_tripleRamsey_of_robust_queries hn hA hN e he hcof c e₀ δ κ hκ (hfun N hN)
  intro E
  exact hpres (queryWitnessFormula.{u} κ hκ) (queryWitnessFormula_isPi κ hκ)
    (mPair (mPair c e₀) E) (hrob E)

end Pigeonhole_Principle.GroundTriples
