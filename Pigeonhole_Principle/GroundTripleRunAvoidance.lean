module

public import Pigeonhole_Principle.GroundTripleRunLog
public import Pigeonhole_Principle.TripleUnionAvoidance

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem RunTrace.zero_of_misses_log (hI0 : ModelsISigma 0 M ∅)
    {p T Q c R τ : M} (hc : RunTrace p T Q c) (hR : RunLog p T Q c R)
    (hτ : τ < tripleIndexBound (parameterE p))
    (hmiss : ∀ k < 3 * parameterE0 p, bitM (rowAt R k) τ ≠ 1) :
    ∀ j ≤ runLength p T, colorValue (seqAt (runWidth p) c j) τ = 0 := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ runLength p T → colorValue (seqAt (runWidth p) c (v 0)) τ = 0) :=
    ((Delta0Function.var 0).le (.const _)).imp
      ((Delta0Function.seq hI0 (.const 2)
        (.seq hI0 (.const _) (.const _) (.var 0)) (.const τ)).eq (.const 0))
  apply hp.induction hI0
  · intro _
    change colorValue (seqAt (runWidth p) c 0) τ = 0
    rw [hc.2.1]
    exact seqAt_zero _ _
  · intro j ih hj
    change j + 1 ≤ runLength p T at hj
    change j ≤ runLength p T → colorValue (seqAt (runWidth p) c j) τ = 0 at ih
    have hj' := add_one_le_iff.mp hj
    have hz := ih hj'.le
    change colorValue (seqAt (runWidth p) c (j + 1)) τ = 0
    rw [hc.2.2 j hj']
    classical
    by_cases htr : RequestTrigger Q (scanIndex p j) (scanTime p j)
    · rw [stepColor, ite_eq_left htr]
      by_contra hn
      have he : 0 < parameterE0 p := by
        by_contra he
        have heq : parameterE0 p = 0 := le_antisymm (le_of_not_gt he) zero_le
        simp only [runLength, heq, zero_mul] at hj'
        exact not_lt_of_ge zero_le hj'
      have hei := scanIndex_lt hI0 he j
      have ht := scanTime_le hI0 he hj'
      have hjrec : parameterE0 p * scanTime p j + scanIndex p j = j :=
        mul_divM_add_modM hI0 he
      have hbad (a : M) (ha : a < 3)
          (hb : bitM (resultImage
            (processEncoded p (mUnpair1 (scanTime p j)) (seqAt (runWidth p) c j)) a) τ = 1) :
          False := by
        have hs := hR.slot hI0 hei ha htr ht
        rw [hjrec] at hs
        exact hmiss (3 * scanIndex p j + a) (logSlot_lt hei ha) (hs.symm ▸ hb)
      have hd := processRequest_domain hI0 p
        (rowAt (mUnpair1 (scanTime p j)) 0) (rowAt (mUnpair1 (scanTime p j)) 1)
        (rowAt (mUnpair1 (scanTime p j)) 2) (rowAt (mUnpair1 (scanTime p j)) 3)
        (rowAt (mUnpair1 (scanTime p j)) 4) (rowAt (mUnpair1 (scanTime p j)) 5)
        (seqAt (runWidth p) c j) τ hτ hn
      rcases hd with hn | h₁ | h₂ | h₃
      · exact hn hz
      · exact hbad 0 (by norm_num) (by simpa [resultImage, processEncoded] using h₁)
      · exact hbad 1 (by norm_num) (by simpa [resultImage, processEncoded] using h₂)
      · exact hbad 2 (by norm_num) (by simpa [resultImage, processEncoded] using h₃)
    · simpa only [stepColor, ite_eq_right htr] using hz

theorem runColor_has_uncolored_triple (hI0 : ModelsISigma 0 M ∅) (p T Q σ : M)
    (he : 2 ≤ parameterE0 p) (hσ : IncreasingRow (parameterC p) (parameterE p) σ)
    (hRamsey : ramseyBound 3 (parameterE0 p + 1) (3 * parameterE0 p) ≤ parameterC p) :
    ∃ τ < tripleIndexBound (parameterC p), TripleBelow (parameterC p) τ ∧
      colorValue (runColor p T Q) (rowTriple σ τ) = 0 := by
  obtain ⟨R, hR⟩ := exists_runLog hI0 p T Q (traceCode p T Q)
  have hk : 0 < 3 * parameterE0 p :=
    mul_pos (by norm_num) (lt_of_lt_of_le ExpArith.two_pos he)
  obtain ⟨τ, hτ, htri, hmiss⟩ := exists_triple_outside_coded_union hI0
    (parameterE p) (parameterC p) σ (3 * parameterE0 p) (parameterE0 p) R hk hσ
    (fun j hj ↦ hR.cliqueBound hI0 he hj) hRamsey
  refine ⟨τ, hτ, htri, ?_⟩
  exact (traceCode_spec hI0 p T Q).zero_of_misses_log hI0 hR
    ((hσ.rowTriple_below hI0 htri).lt_bound hI0) hmiss _ le_rfl

end Pigeonhole_Principle.GroundTriples
