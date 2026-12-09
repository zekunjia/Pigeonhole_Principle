module

public import Pigeonhole_Principle.CofinalCollectionExtension
public import Pigeonhole_Principle.CollectionRamsey
public import Pigeonhole_Principle.CollectionWitnessSystems

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M : Type u} [ExpArith M]

/-- Every countable model of IΣₙ has a countable cofinal Σₙ₊₁-elementary extension satisfying
Σₙ₊₁ collection. A ground-model witness system is total there exactly when each input has
a witness below one common ground-model bound. -/
theorem exists_collection_extension_with_bounded_witness_criterion {n : ℕ} [Countable M]
    (hM : ModelsFirstOrderISigma (n + 1) M) :
    ∃ (K : Type u) (arith : ExpArith K),
      let _ : ExpArith K := arith
      ∃ (e : M → K) (he : IsSigmaElementary (n + 2) e),
        Countable K ∧ ModelsFirstOrderISigma (n + 1) K ∧
        ModelsFirstOrderBSigma (n + 2) K ∧ IsCofinalMap e ∧
        ModelsWPHP (n + 2) K ∧
        (∀ r : ℕ, 0 < r → ModelsFRT r (n + 2) K) ∧
        ∀ S : WitnessSystem (n + 1) M,
          (S.map he).Total ↔ ∃ B : M,
            {x : M | S.Mem x} =
              {x : M | S.Mem x ∧ ∃ z < B, S.Rel x z} := by
  obtain ⟨K, arith, e, he, hcount, hI, hB, hcof⟩ :=
    exists_countable_cofinal_collection_extension hM
  let _ : ExpArith K := arith
  exact ⟨K, arith, e, he, hcount, hI, hB, hcof,
    modelsWPHP_of_collection hI hB,
    fun _ hr ↦ modelsFRT_of_collection hI hB hr,
    fun S ↦ WitnessSystem.total_map_iff_source_set_eq_stage hM hI hB he hcof S⟩

end Pigeonhole_Principle
