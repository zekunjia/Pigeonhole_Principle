module

public import Pigeonhole_Principle.RobustArrayTransfer

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u v

variable {M : Type u} [ExpArith M]

namespace CodedUltrapower

theorem robustIn_of_requirements {A : Type v} {n : ℕ} (hn : 1 ≤ n)
    (D : M) (U : Ultrafilter {i : M // i < D}) (hI0 : ModelsISigma 0 M ∅)
    (hM : ModelsFirstOrderISigma n M) (e : A → M) (δ : M)
    (Φ : FOFormula 3) (hΦ : Φ.IsPi n) (p : M)
    (hreq : ∀ (h : ℕ) (L l : A),
      RobustWidths (hM.mono hn) δ (h : M) (e L) (e l) →
        ∀ F : M, ∃ W Z : M, Selection (h : M) (e L) W (e l) ∧
          {q | ArrayWitnessList Φ p (h : M) (e L) W
            (rowAt F q.val) (rowAt Z q.val)} ∈ U) :
    RobustIn (ModelsFirstOrderISigma.mono (modelsFirstOrderISigma D U hI0 hM) hn)
      (embed D U hI0 ∘ e) (embed D U hI0 δ) Φ (embed D U hI0 p) := by
  let he : IsSigmaElementary (n + 1) (embed D U hI0) := embed_isSigmaElementary D U hI0 hM
  have hN0 : ModelsISigma 0 (Carrier D U hI0) ∅ := modelsISigma_zero D U hI0
  intro h L l hwidth a
  have hwidth' : RobustWidths (ModelsFirstOrderISigma.mono (modelsFirstOrderISigma D U hI0 hM) hn)
      (embed D U hI0 δ) (embed D U hI0 (h : M))
      (embed D U hI0 (e L)) (embed D U hI0 (e l)) := by
    simpa only [Function.comp_apply, he.map_natCast] using hwidth
  have hsource := IsSigmaElementary.robustWidths_reflect he (by omega)
    (hM.mono hn) (ModelsFirstOrderISigma.mono (modelsFirstOrderISigma D U hI0 hM) hn)
    δ (h : M) (e L) (e l) hwidth'
  obtain ⟨F, rfl⟩ := ofPackedRow_surjective D U hI0 a
  obtain ⟨W, Z, hW, hZ⟩ := hreq h L l hsource F
  refine ⟨embed D U hI0 W, ofPackedRow D U hI0 Z, ?_, ?_⟩
  · have ht := (he.selection_iff hI0 hN0 (h : M) (e L) W (e l)).mp hW
    simpa only [he.map_natCast, Function.comp_apply] using ht
  · have ht := (arrayWitnessList_packedRows_iff D U hI0 hM Φ hΦ p (h : M) (e L) W F Z).mpr hZ
    simpa only [he.map_natCast, Function.comp_apply] using ht

end CodedUltrapower

end Pigeonhole_Principle
