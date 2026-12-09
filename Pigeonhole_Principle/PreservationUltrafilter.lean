module

public import Pigeonhole_Principle.SparseRequirements
public import Pigeonhole_Principle.WeightAveragingRequirement
public import Pigeonhole_Principle.UltrapowerCuts
public import Pigeonhole_Principle.SyntaxCountability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] [Countable M] {n : ℕ}

theorem exists_preservation_ultrafilter (hM : ModelsFirstOrderISigma n M)
    (h : M) (hh : 0 < h) (stage : M → M)
    (hstage : ∀ W, cardMask (2 * h) (stage W) ≤ h)
    (hmono : ∀ W V, W ≤ V → ∀ x < 2 * h,
      bitM (stage W) x = 1 → bitM (stage V) x = 1)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    ∃ U : Ultrafilter {x : M // x < 2 * h},
      (∀ W : M, {x | bitM (stage W) x.val ≠ 1} ∈ U) ∧
      (∀ S : WitnessSystem n M, S.RowConcentrated →
        ∀ R : RawWeightFamily M, R.Valid S.bound S.code (2 * h) →
          ∀ k : ℕ, 0 < k → ∃ E : M, WeightRequirementResult S R k (2 * h) E ∧
            {x | bitM E x.val ≠ 1} ∈ U) ∧
      ∀ I ∈ cuts, ∀ K c : M,
        ∃ a : M, a ∈ I ∧ ∃ b : M, b ∉ I ∧
          {x | seqAt K c x.val ≤ a ∨ b ≤ seqAt K c x.val} ∈ U := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hD : 0 < 2 * h := mul_pos ExpArith.two_pos hh
  let _ : Countable cuts := hcount.to_subtype
  let Req := (WitnessSystem n M × RawWeightFamily M × ℕ) ⊕ (cuts × M × M)
  let Good : Req → M → Prop := fun r E ↦ match r with
    | Sum.inl (S, R, k) => S.RowConcentrated → R.Valid S.bound S.code (2 * h) →
        0 < k → WeightRequirementResult S R k (2 * h) E
    | Sum.inr (I, K, c) => ∃ a : M, a ∈ I.val ∧ ∃ b : M, b ∉ I.val ∧
        ∀ x < 2 * h, bitM E x ≠ 1 → seqAt K c x ≤ a ∨ b ≤ seqAt K c x
  have hGood (r : Req) (j : ℕ) : ∃ E < exp2 (2 * h),
      ((2 ^ (j + 3) : ℕ) : M) * cardMask (2 * h) E < 2 * h ∧ Good r E := by
    have ht : 0 < (2 : ℕ) ^ (j + 3) := pow_pos (by decide) _
    rcases r with ⟨S, R, k⟩ | ⟨I, K, c⟩
    · by_cases hv : S.RowConcentrated ∧ R.Valid S.bound S.code (2 * h) ∧ 0 < k
      · obtain ⟨E, hE, hsmall, hresult⟩ := exists_weightRequirementResult hM S hv.1
          R (2 * h) hD hv.2.1 k (2 ^ (j + 3)) hv.2.2 ht
        exact ⟨E, hE, hsmall, fun _ _ _ ↦ hresult⟩
      · refine ⟨0, exp2_pos _, ?_, ?_⟩
        · simpa only [cardMask_zero hI0, mul_zero] using hD
        · exact fun hS hR hk ↦ (hv ⟨hS, hR, hk⟩).elim
    · exact exists_cut_exception_mask hI0 (2 * h) hD K c (hcuts I.val I.property)
        (2 ^ (j + 3)) ht
  obtain ⟨U, hstageU, hreq⟩ := exists_ultrafilter_satisfying_countable_requirements
    hI0 h hh stage hstage hmono Good hGood
  refine ⟨U, hstageU, ?_, ?_⟩
  · intro S hS R hR k hk
    obtain ⟨E, hE, hEU⟩ := hreq (Sum.inl (S, R, k))
    exact ⟨E, hE hS hR hk, hEU⟩
  · intro I hI K c
    obtain ⟨E, ⟨a, ha, b, hb, hside⟩, hEU⟩ := hreq (Sum.inr (⟨I, hI⟩, K, c))
    exact ⟨a, ha, b, hb, Filter.mem_of_superset hEU (fun x hx ↦ hside x.val x.property hx)⟩

end Pigeonhole_Principle
