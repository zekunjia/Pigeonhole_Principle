module

public import Pigeonhole_Principle.PairCounterexamples
public import Pigeonhole_Principle.ExponentialPairRamsey

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def erTwoTwo (a : M) : M := a * exp2 (2 * a)

theorem no_pairColor_code_of_no_homogeneous
    (hI0 : ModelsISigma 0 M ∅) {p : ℕ} (θ : FOFormula (p + 3))
    (v : Fin p → M) {a b : M} (ha : 1 ≤ a) (hb : erTwoTwo a ≤ b)
    (hno : ∀ H i : M, i < 2 → ¬ PairFormulaHomogeneousMask θ v a b H i) :
    ∀ C : M, ¬ ∀ x y : M, x < y → y < b →
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) (pairColor C x y)) := by
  intro C hC
  obtain ⟨A, hA, hcard, _hfull⟩ := exists_full_mask hI0 b
  have hsize : a * exp2 (2 * a) ≤ cardMask b A := by rw [hcard]; exact hb
  obtain ⟨i, hi, H, hH, hcardH, _hsub, hhom⟩ :=
    coded_ramsey_pairs_erTwo hI0 b C A a ha hA hsize
  apply hno H i hi
  refine ⟨hH, hcardH, fun x hx y hy hHx hHy hxy ↦ ?_⟩
  have h := hC x y hxy hy
  rwa [hhom x hx y hy hHx hHy hxy] at h

theorem PairCounterexample.exists_uncoded
    (hI0 : ModelsISigma 0 M ∅) {θ : FOFormula 4} {a : M}
    (h : PairCounterexample θ a) (ha : 1 ≤ a) {b : M} (hb : erTwoTwo a ≤ b) :
    ∃ p : M, PairFormulaColoring θ ![p] b ∧ PairFormulaTransitive θ ![p] b ∧
      (∀ H i : M, i < 2 → ¬ PairFormulaHomogeneousMask θ ![p] a b H i) ∧
      ∀ C : M, ¬ ∀ x y : M, x < y → y < b →
        FOHolds θ ![p, x, y, pairColor C x y] := by
  obtain ⟨p, hc, ht, hno⟩ := h b
  refine ⟨p, hc, ht, hno, ?_⟩
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using
    no_pairColor_code_of_no_homogeneous hI0 θ ![p] ha hb hno

end Pigeonhole_Principle
