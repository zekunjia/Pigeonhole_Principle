module

public import Pigeonhole_Principle.UniformArrayWitnessFormula
public import Pigeonhole_Principle.UniformBoundedTransfer
public import Pigeonhole_Principle.PackedRowTransfer

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem IsSigmaElementary.selection_iff {k : ℕ} {e : M → N}
    (he : IsSigmaElementary k e) (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (h L W l : M) :
    Selection h L W l ↔ Selection (e h) (e L) (e W) (e l) := by
  have hv : e ∘ ![h, L, W, l] = ![e h, e L, e W, e l] := by
    ext j
    fin_cases j <;> rfl
  have ht := he.delta0 PairProductSyntax.selection.{u}.delta0 ![h, L, W, l]
  rw [hv, PairProductSyntax.selection_iff hM0, PairProductSyntax.selection_iff hN0] at ht
  exact ht

theorem IsSigmaElementary.robustWidths_reflect {k : ℕ} {e : M → N}
    (he : IsSigmaElementary k e) (hk : 1 ≤ k)
    (hM1 : ModelsFirstOrderISigma 1 M) (hN1 : ModelsFirstOrderISigma 1 N)
    (δ h L l : M)
    (hwidth : RobustWidths hN1 (e δ) (e h) (e L) (e l)) :
    RobustWidths hM1 δ h L l := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM1.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN1.zero
  intro j hj
  have hw := hwidth (e j) (he.strictMono hj)
  rw [← he.map_rowAt hM0 hN0, ← he.map_rowAt hM0 hN0,
    ← IsSigmaElementary.map_towerM (he.mono hk) hM1 hN1 δ (rowAt l j)] at hw
  have he2 : e (2 : M) = (2 : N) := by simpa using he.map_natCast 2
  exact ⟨(he.le_iff _ _).mpr (he2.symm ▸ hw.1), (he.le_iff _ _).mpr hw.2⟩

namespace CodedUltrapower

variable (D : M) (U : Ultrafilter {i : M // i < D}) (hI0 : ModelsISigma 0 M ∅)

theorem arrayWitnessList_packedRows_iff {n : ℕ} (hM : ModelsFirstOrderISigma n M)
    (Φ : FOFormula 3) (hΦ : Φ.IsPi n) (p h L W F Z : M) :
    ArrayWitnessList Φ (embed D U hI0 p) (embed D U hI0 h) (embed D U hI0 L)
      (embed D U hI0 W) (ofPackedRow D U hI0 F) (ofPackedRow D U hI0 Z) ↔
      ∀ᶠ i in (U : Filter {i : M // i < D}),
        ArrayWitnessList Φ p h L W (rowAt F i.val) (rowAt Z i.val) := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_arrayWitnessListFormula.{u} Φ hΦ
  let f : Fin 6 → (Fin 1 → M) → M :=
    ![fun _ ↦ p, fun _ ↦ h, fun _ ↦ L, fun _ ↦ W,
      fun v ↦ rowAt F (v 0), fun v ↦ rowAt Z (v 0)]
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    fin_cases j
    · exact .const p
    · exact .const h
    · exact .const L
    · exact .const W
    · exact .rowAt hI0 (.const F) (.var 0)
    · exact .rowAt hI0 (.const Z) (.var 0)
  have hv : (fun j ↦ ofDefinable D U hI0 (hf j)) =
      ![embed D U hI0 p, embed D U hI0 h, embed D U hI0 L, embed D U hI0 W,
        ofPackedRow D U hI0 F, ofPackedRow D U hI0 Z] := by
    ext j
    fin_cases j <;> rfl
  have hs (i : {i : M // i < D}) : (fun j ↦ f j ![i.val]) =
      ![p, h, L, W, rowAt F i.val, rowAt Z i.val] := by
    ext j
    fin_cases j <;> rfl
  have hl := hasLos_pi D U hI0 hM hψ f hf
  rw [hv, hψiff (Carrier D U hI0) (modelsISigma_zero D U hI0)] at hl
  exact hl.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ by
    rw [hs, hψiff M hI0]))

end CodedUltrapower

end Pigeonhole_Principle
