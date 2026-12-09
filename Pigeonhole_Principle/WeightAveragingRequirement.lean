module

public import Pigeonhole_Principle.WeightAveraging
public import Pigeonhole_Principle.InternalSumsTraces
public import Pigeonhole_Principle.WeightRequirements

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {n : ℕ}

theorem exists_weightRequirementResult (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) (hconc : S.RowConcentrated)
    (R : RawWeightFamily M) (D : M) (hD : 0 < D)
    (hvalid : R.Valid S.bound S.code D)
    (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    ∃ E < exp2 D, (t : M) * cardMask D E < D ∧ WeightRequirementResult S R k D E := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let f : (Fin 2 → M) → M := fun v ↦ seqAt (R.entry 0 (v 0)) (R.entry 1 (v 0)) (v 1)
  have hf : Delta0Function f := R.delta0_value hI0
  have hfb (v : Fin 2 → M) : f v < exp2 (exp2 (R 0).1) := R.value_lt hI0 _ _
  let N := InternalSumFamily.masked hI0 hf S.bound S.code (exp2 (R 0).1) hfb
  have hnorm (i : M) (hi : i < D) :
      N.sum ![i, S.bound] = seqAt (R.entry 2 i) (R.entry 3 i) S.bound := by
    have hrow : CodedRowSum S.bound S.code (R.entry 0 i) (R.entry 1 i)
        (R.entry 2 i) (R.entry 3 i) := (hvalid i hi).2.1
    exact IsInternalSum.congr hI0
      (N.definable.binary_comp (.const i) (.var 0))
      (Delta0Function.seq hI0 (.const (R.entry 2 i)) (.const (R.entry 3 i)) (.var 0))
      (N.spec_binary i) ⟨hrow.2.1, hrow.2.2⟩ (fun _ _ ↦ rfl) S.bound le_rfl
  have hpos (i : M) (hi : i < D) : 0 < N.sum ![i, S.bound] := by
    rw [hnorm i hi]
    exact (hvalid i hi).2.2
  obtain ⟨W, H, hH, RH, _G, _hG, E, hE, _hgood, hbad, _hcard, hsmall⟩ :=
    (hconc.concentrated hI0).averaged hI D hD hf (exp2 (R 0).1) hfb N hpos k t hk ht
  obtain ⟨J, Kout, cout, _hcout, htraces⟩ := RH.exists_coded_traces hI0 D
  refine ⟨E, hE, hsmall, W, H, J, Kout, cout, hH, fun i hi ↦ ?_⟩
  obtain ⟨hcode, hsum, heq⟩ := htraces i hi
  refine ⟨⟨hcode, hsum.1, hsum.2⟩, fun hgood ↦ ?_⟩
  rw [heq S.bound le_rfl, ← hnorm i hi]
  exact lt_of_not_ge (fun hle ↦ hgood ((hbad i hi).mpr hle))

end Pigeonhole_Principle
