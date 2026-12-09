module

public import Pigeonhole_Principle.DefinablePairColoring
public import Pigeonhole_Principle.FiniteRamseyScheme
public import Pigeonhole_Principle.PairRamsey

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem finiteRamsey_pairs_bound {n : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) :
    ModelsFRTTwoPairsBound n M (fun a ↦ exp2 (4 * a)) := by
  intro a p θ hθ v hcolor
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨C, _hC, hgraph⟩ :=
    exists_pairColor_graph_code hn hI θ hθ v (exp2 (4 * a)) hcolor
  obtain ⟨i, hi, H, hH, hcard, hhom⟩ := coded_ramsey_pairs hI0 C a
  refine ⟨H, i, hi, hH, hcard, fun x hx y hy hHx hHy hxy ↦ ?_⟩
  exact (hgraph x y hxy hy i hi).mp (hhom x hx y hy hHx hHy hxy)

theorem finiteRamsey_pairs {n : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) : ModelsFRTTwoPairs n M :=
  (finiteRamsey_pairs_bound hn hI).toScheme

theorem finiteRamsey_pairs_sequence {n : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) : ModelsFRTTwoPairsSequence n M :=
  (modelsFRTTwoPairs_iff_sequence
    ((modelsFirstOrderISigma_iff 0 M).mp hI.zero) n).mp (finiteRamsey_pairs hn hI)

theorem finiteRamsey_pairs_sequence_bound {n p : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : FOFormula (p + 3)) (hθ : θ.IsSigma n)
    (a : M) (v : Fin p → M)
    (hcolor : PairFormulaColoring θ v (exp2 (4 * a))) :
    ∃ c : M, ∃ i < 2,
      PairFormulaHomogeneousSequence θ v a (exp2 (4 * a)) c i := by
  obtain ⟨H, i, hi, hH⟩ := finiteRamsey_pairs_bound hn hI a θ hθ v hcolor
  obtain ⟨c, hc⟩ := hH.exists_sequence
    ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)
  exact ⟨c, i, hi, hc⟩

theorem printed_first_question (n : ℕ)
    (hI : ModelsFirstOrderISigma (n + 1) M) :
    ModelsFRTTwoPairsSequence (n + 1) M :=
  finiteRamsey_pairs_sequence (Nat.le_add_left 1 n) hI

theorem finiteRamsey_pairs_nat {n : ℕ} (hn : 1 ≤ n) :
    ModelsFRTTwoPairsSequence n ℕ :=
  finiteRamsey_pairs_sequence hn (modelsFirstOrderISigma_nat n)

end Pigeonhole_Principle
