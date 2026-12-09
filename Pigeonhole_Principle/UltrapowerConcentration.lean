module

public import Pigeonhole_Principle.UltrapowerWeightRows
public import Pigeonhole_Principle.StageExtensionResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace CodedUltrapower

theorem rowConcentrated_of_requirements {n : ℕ} (D : M)
    (U : Ultrafilter {i : M // i < D}) (hI0 : ModelsISigma 0 M ∅)
    (hM : ModelsFirstOrderISigma n M) (S : WitnessSystem n M)
    (hreq : ∀ R : RawWeightFamily M, R.Valid S.bound S.code D →
      ∀ k : ℕ, 0 < k → ∃ E : M, WeightRequirementResult S R k D E ∧
        {i | bitM E i.val ≠ 1} ∈ U) :
    (S.map (embed_isSigmaElementary D U hI0 hM)).RowConcentrated := by
  let he : IsSigmaElementary (n + 1) (embed D U hI0) :=
    embed_isSigmaElementary D U hI0 hM
  have hN : ModelsFirstOrderISigma n (Carrier D U hI0) :=
    modelsFirstOrderISigma D U hI0 hM
  intro K c hc L d hd hpos k hk
  have hvalid : ValidWeightRow (embed D U hI0 S.bound) (embed D U hI0 S.code)
      ![K, c, L, d] := ⟨hc, hd, hpos⟩
  obtain ⟨R, hR, hrep⟩ := exists_valid_weight_representatives D U hI0 S.bound S.code
    ![K, c, L, d] hvalid
  have hK : ofRow D U hI0 (R 0).1 (R 0).2 = K := hrep 0
  have hc' : ofRow D U hI0 (R 1).1 (R 1).2 = c := hrep 1
  have hL : ofRow D U hI0 (R 2).1 (R 2).2 = L := hrep 2
  have hd' : ofRow D U hI0 (R 3).1 (R 3).2 = d := hrep 3
  obtain ⟨E, ⟨W, H, J, Kout, cout, hH, hdata⟩, hE⟩ := hreq R hR k hk
  refine ⟨embed D U hI0 W, embed D U hI0 H, embed D U hI0 J,
    ofRow D U hI0 Kout cout, (isRemaining_iff_isRemaining_map hM hN he S W H).mp hH, ?_, ?_⟩
  · have hsum := (codedRowSum_rows_iff D U hI0 S.bound H R J Kout cout).mpr
      (Filter.Eventually.of_forall fun i ↦ (hdata i.val i.property).1)
    simpa only [WitnessSystem.map_bound, hK, hc'] using hsum
  · have hsmall := (scaled_sum_rows_iff D U hI0 S.bound R k J Kout cout).mpr
      (Filter.mem_of_superset hE fun i hi ↦ (hdata i.val i.property).2 hi)
    simpa only [WitnessSystem.map_bound, hL, hd'] using hsmall

end CodedUltrapower

end Pigeonhole_Principle
