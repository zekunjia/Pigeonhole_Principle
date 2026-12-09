module

public import Pigeonhole_Principle.GroundTripleRunProperties

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem RunTrace.same_prefix (hI0 : ModelsISigma 0 M ∅) {p T T' Q Q' c d : M}
    (hc : RunTrace p T Q c) (hd : RunTrace p T' Q' d)
    (hNN' : runLength p T ≤ runLength p T')
    (htr : ∀ j < runLength p T,
      RequestTrigger Q (scanIndex p j) (scanTime p j) ↔
        RequestTrigger Q' (scanIndex p j) (scanTime p j)) :
    ∀ j ≤ runLength p T, seqAt (runWidth p) c j = seqAt (runWidth p) d j := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ runLength p T → seqAt (runWidth p) c (v 0) = seqAt (runWidth p) d (v 0)) :=
    ((Delta0Function.var 0).le (.const _)).imp
      ((Delta0Function.seq hI0 (.const _) (.const _) (.var 0)).eq
        (.seq hI0 (.const _) (.const _) (.var 0)))
  apply hp.induction hI0
  · intro _
    exact hc.2.1.trans hd.2.1.symm
  · intro j ih hj
    have hj' := add_one_le_iff.mp hj
    change j ≤ runLength p T → seqAt (runWidth p) c j = seqAt (runWidth p) d j at ih
    change seqAt (runWidth p) c (j + 1) = seqAt (runWidth p) d (j + 1)
    rw [hc.2.2 j hj', hd.2.2 j (hj'.trans_le hNN'), ih hj'.le]
    classical
    simp only [stepColor, htr j hj']

theorem runColor_extends_tables (hI0 : ModelsISigma 0 M ∅)
    {C : FOFormula 3} {p T T' Q Q' : M}
    (hQ : RequestTable C (parameterA p) (parameterE0 p) T Q)
    (hQ' : RequestTable C (parameterA p) (parameterE0 p) T' Q') (hTT' : T ≤ T') :
    Extends (parameterE p) (runColor p T Q) (runColor p T' Q') := by
  have hc := traceCode_spec hI0 p T Q
  have hd := traceCode_spec hI0 p T' Q'
  have hNN' : runLength p T ≤ runLength p T' :=
    mul_le_mul_of_nonneg_left (add_le_add hTT' le_rfl) zero_le
  have hpre := hc.same_prefix hI0 hd hNN' (by
    intro j hj
    have he : 0 < parameterE0 p := by
      by_contra hn
      have hz : parameterE0 p = 0 := le_antisymm (le_of_not_gt hn) zero_le
      simp only [runLength, hz, zero_mul] at hj
      exact not_lt_of_ge zero_le hj
    exact requestTable_initial_segment hQ hQ' hTT' (scanIndex_lt hI0 he j)
      (scanTime_le hI0 he hj)) (runLength p T) le_rfl
  have hext := hd.extends hI0 hNN' le_rfl
  change Extends (parameterE p)
    (seqAt (runWidth p) (traceCode p T Q) (runLength p T))
    (seqAt (runWidth p) (traceCode p T' Q') (runLength p T'))
  rw [hpre]
  exact hext

theorem runColor_unique_color (hI0 : ModelsISigma 0 M ∅)
    {C : FOFormula 3} {p T T' Q Q' τ i i' : M}
    (hQ : RequestTable C (parameterA p) (parameterE0 p) T Q)
    (hQ' : RequestTable C (parameterA p) (parameterE0 p) T' Q')
    (hi : HasColor (runColor p T Q) τ i) (hi' : HasColor (runColor p T' Q') τ i')
    (hτ : τ < tripleIndexBound (parameterE p)) : i = i' := by
  rcases le_total T T' with htt | htt
  · have hh := (runColor_extends_tables hI0 hQ hQ' htt).hasColor hτ hi
    exact add_right_cancel (hh.1.symm.trans hi'.1)
  · have hh := (runColor_extends_tables hI0 hQ' hQ htt).hasColor hτ hi'
    exact add_right_cancel (hi.1.symm.trans hh.1)

end Pigeonhole_Principle.GroundTriples
