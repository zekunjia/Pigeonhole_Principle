module

public import Pigeonhole_Principle.CofinalHullLogic
public import Pigeonhole_Principle.ElementaryExtensionResults

@[expose] public section

namespace Pigeonhole_Principle

universe u

theorem exists_countable_cofinal_collection_extension
    {M : Type u} [ExpArith M] [Countable M] {n : ℕ}
    (hM : ModelsFirstOrderISigma n M) :
    ∃ (K : Type u) (arith : ExpArith K),
      let _ : ExpArith K := arith
      ∃ (e : M → K) (_he : IsSigmaElementary (n + 1) e),
        Countable K ∧ ModelsFirstOrderISigma n K ∧
        ModelsFirstOrderBSigma (n + 1) K ∧ IsCofinalMap e := by
  obtain ⟨N, arith, e, he, hNcount, hN, c, hc⟩ :=
    exists_countable_proper_elementary_extension hM
  let _ : ExpArith N := arith
  let _ : Countable N := hNcount
  refine ⟨CofinalHull (he.sigma 0), inferInstance, CofinalHull.embed (he.sigma 0),
    CofinalHull.embed_isSigmaElementary he hM ((modelsFirstOrderISigma_iff 0 N).mp hN.zero),
    inferInstance, CofinalHull.modelsFirstOrderISigma he hM hN,
    CofinalHull.modelsFirstOrderBSigma he hM hN c hc, CofinalHull.cofinal (he.sigma 0)⟩

end Pigeonhole_Principle
