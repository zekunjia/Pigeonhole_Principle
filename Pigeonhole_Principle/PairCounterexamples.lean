module

public import Pigeonhole_Principle.PartitionConcentrationBound
public import Pigeonhole_Principle.PackedComparisonFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def PairFormulaTransitive {p : ℕ} (θ : FOFormula (p + 3))
    (v : Fin p → M) (b : M) : Prop :=
  ∀ x y z i : M, x < y → y < z → z < b →
    FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i) →
    FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v y) z) i) →
    FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) z) i)

def PairCounterexample (θ : FOFormula 4) (a : M) : Prop :=
  ∀ b : M, ∃ p : M,
    PairFormulaColoring θ ![p] b ∧ PairFormulaTransitive θ ![p] b ∧
      ∀ H i : M, i < 2 → ¬ PairFormulaHomogeneousMask θ ![p] a b H i

theorem PairCounterexample.not_modelsFRTTwoPairs {n : ℕ} {θ : FOFormula 4}
    (hθ : θ.IsSigma n) {a : M} (h : PairCounterexample θ a) :
    ¬ ModelsFRTTwoPairs n M := by
  intro hF
  obtain ⟨b, hb⟩ := hF (p := 1) θ hθ a
  obtain ⟨p, hp, _ht, hnone⟩ := h b
  obtain ⟨H, i, hi, hhom⟩ := hb ![p] hp
  exact hnone H i hi hhom

theorem PairFormulaColoring.restrict {p : ℕ} {θ : FOFormula (p + 3)}
    {v : Fin p → M} {b s : M} (h : PairFormulaColoring θ v s) (hbs : b ≤ s) :
    PairFormulaColoring θ v b := fun x y hxy hy ↦ h x y hxy (hy.trans_le hbs)

theorem PairFormulaTransitive.restrict {p : ℕ} {θ : FOFormula (p + 3)}
    {v : Fin p → M} {b s : M} (h : PairFormulaTransitive θ v s) (hbs : b ≤ s) :
    PairFormulaTransitive θ v b :=
  fun x y z i hxy hyz hz ↦ h x y z i hxy hyz (hz.trans_le hbs)

namespace PartitionSystem

variable {n : ℕ} (P : PartitionSystem n M)

theorem coloring_of_rawColor_iff
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {p : ℕ} {θ : FOFormula (p + 3)} {v : Fin p → M}
    (hθ : ∀ x y i : M,
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i) ↔
        ComparisonFormula.RawColor P.system.formula P.system.values P.size x y i) :
    PairFormulaColoring θ v P.size ∧ PairFormulaTransitive θ v P.size := by
  constructor
  · intro x y hxy hy
    obtain ⟨i, hi, huniq⟩ := P.rawColor_total_unique hI hT hxy hy
    refine ⟨i, ⟨hi.1, (hθ x y i).mpr hi.2⟩, fun j hj ↦ ?_⟩
    exact huniq j ⟨hj.1, (hθ x y j).mp hj.2⟩
  · intro x y z i hxy hyz hz hxyc hyzc
    exact (hθ x z i).mpr
      (P.rawColor_trans hI hT hxy hyz hz ((hθ x y i).mp hxyc) ((hθ y z i).mp hyzc))

theorem no_homogeneousMask_of_rawColor_iff
    (hI : ModelsFirstOrderISigma n M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    {p : ℕ} {θ : FOFormula (p + 3)} {v : Fin p → M}
    (hθ : ∀ x y i : M,
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i) ↔
        ComparisonFormula.RawColor P.system.formula P.system.values P.size x y i)
    {s : M} (hs : s ≤ P.size) (H i : M) (hi : i < 2) :
    ¬ PairFormulaHomogeneousMask θ v (2 * b + 1) s H i := by
  intro h
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨c, hc, hbound, hinc, hhom⟩ := h.exists_sequence hI0
  apply P.no_homogeneous_two_mul_add_one hI hconc hb hwidth s c i hi
  exact ⟨hc, fun j hj ↦ (hbound j hj).trans_le hs, hinc,
    fun j l hjl hl ↦ (hθ _ _ i).mp (hhom j l hjl hl)⟩

theorem counterexample_on_subinterval
    (hI : ModelsFirstOrderISigma n M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    {p : ℕ} {θ : FOFormula (p + 3)} {v : Fin p → M}
    (hθ : ∀ x y i : M,
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc v x) y) i) ↔
        ComparisonFormula.RawColor P.system.formula P.system.values P.size x y i)
    {s : M} (hs : s ≤ P.size) :
    PairFormulaColoring θ v s ∧ PairFormulaTransitive θ v s ∧
      ∀ H i : M, i < 2 → ¬ PairFormulaHomogeneousMask θ v (2 * b + 1) s H i := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨hcolor, htrans⟩ := P.coloring_of_rawColor_iff hI (hconc.total hI0) hθ
  exact ⟨hcolor.restrict hs, htrans.restrict hs,
    P.no_homogeneousMask_of_rawColor_iff hI hconc hb hwidth hθ hs⟩

end PartitionSystem

end Pigeonhole_Principle
