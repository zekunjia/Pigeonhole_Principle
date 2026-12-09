module

public import Pigeonhole_Principle.BinomialPairRamsey
public import Pigeonhole_Principle.BinomialStandardModel
public import Pigeonhole_Principle.DefinablePairColoring
public import Pigeonhole_Principle.FiniteRamseyScheme

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def binomialPairBound (a : M) : M :=
  binomialM (subM (2 * a) 2) (subM a 1)

theorem binomialPairBound_pred (a : M) (ha : 1 ≤ a) :
    binomialPairBound a = binomialM (subM a 1 + subM a 1) (subM a 1) := by
  have hd : subM a 1 + 1 = a := subM_add_cancel ha
  have htwo : (2 : M) ≤ 2 * a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (zero_le : (0 : M) ≤ 2)
  have hn : subM (2 * a) 2 = subM a 1 + subM a 1 := (subM_eq_iff htwo).mpr (by
    calc
      2 + (subM a 1 + subM a 1) = 2 * (subM a 1 + 1) := by ring
      _ = 2 * a := congrArg (fun z ↦ 2 * z) hd)
  exact congrArg (fun z ↦ binomialM z (subM a 1)) hn

theorem coded_ramsey_pairs_binomial (hI0 : ModelsISigma 0 M ∅)
    (C a : M) (ha : 1 ≤ a) :
    ∃ i < 2, ∃ H < exp2 (binomialPairBound a),
      cardMask (binomialPairBound a) H = a ∧ PairHomogeneous (binomialPairBound a) H C i := by
  rw [binomialPairBound_pred a ha]
  have hd : subM a 1 + 1 = a := subM_add_cancel ha
  simpa only [hd] using coded_ramsey_pairs_binomial_succ hI0 C (subM a 1)

theorem finiteRamsey_pairs_binomial_bound {n : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) :
    ModelsFRTTwoPairsBound n M binomialPairBound := by
  intro a p θ hθ v hcolor
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  by_cases ha0 : a = 0
  · refine ⟨0, 0, ExpArith.two_pos, exp2_pos _, ?_, ?_⟩
    · rw [cardMask_zero hI0, ha0]
    · intro x _hx _y _hy hbit
      exact (zero_ne_one ((bitM_zero x).symm.trans hbit)).elim
  have ha : (1 : M) ≤ a := by
    simpa only [zero_add] using add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm ha0))
  obtain ⟨C, _hC, hgraph⟩ :=
    exists_pairColor_graph_code hn hI θ hθ v (binomialPairBound a) hcolor
  obtain ⟨i, hi, H, hH, hcard, hhom⟩ := coded_ramsey_pairs_binomial hI0 C a ha
  refine ⟨H, i, hi, hH, hcard, fun x hx y hy hHx hHy hxy ↦ ?_⟩
  exact (hgraph x y hxy hy i hi).mp (hhom x hx y hy hHx hHy hxy)

theorem finiteRamsey_pairs_binomial_sequence_bound {n p : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma n)
    (a : M) (v : Fin p → M)
    (hcolor : PairFormulaColoring θ v (binomialM (subM (2 * a) 2) (subM a 1))) :
    ∃ c : M, ∃ i < 2,
      PairFormulaHomogeneousSequence θ v a
        (binomialM (subM (2 * a) 2) (subM a 1)) c i := by
  obtain ⟨H, i, hi, hH⟩ := finiteRamsey_pairs_binomial_bound hn hI a θ hθ v hcolor
  obtain ⟨c, hc⟩ := hH.exists_sequence
    ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)
  exact ⟨c, i, hi, hc⟩

end Pigeonhole_Principle
