module

public import Pigeonhole_Principle.Arithmetic
public import Pigeonhole_Principle.Hypergraph

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def FormulaColoring {r p : ℕ} (θ : FOFormula (p + r + 1))
    (v : Fin p → M) (b k : M) : Prop :=
  ∀ x : Fin r → M, StrictMono x → (∀ t, x t < b) →
    ∃! i : M, i < k ∧ FOHolds θ (Fin.snoc (Fin.append v x) i)

def FormulaHomogeneousSequence {r p : ℕ} (θ : FOFormula (p + r + 1))
    (v : Fin p → M) (a b c i : M) : Prop :=
  c < exp2 (b * a) ∧
    (∀ j < a, seqAt b c j < b) ∧
    (∀ j l : M, j < l → l < a → seqAt b c j < seqAt b c l) ∧
    ∀ j : Fin r → M, StrictMono j → (∀ t, j t < a) →
      FOHolds θ (Fin.snoc (Fin.append v (fun t ↦ seqAt b c (j t))) i)

/-- For each Σₙ formula, number of colors, and target size, some initial segment forces every
coloring of its r-element subsets given by that formula to have a coded homogeneous set of
the target size. -/
def ModelsFRT (r n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + r + 1)), θ.IsSigma n →
    ∀ k : M, 0 < k → ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
      FormulaColoring θ v b k →
        ∃ c : M, ∃ i < k, FormulaHomogeneousSequence θ v a b c i

def ModelsFRTBound (r n : ℕ) (M : Type*) [ExpArith M]
    (bound : M → M → M) : Prop :=
  ∀ a k : M, 0 < k → ∀ {p : ℕ} (θ : FOFormula (p + r + 1)), θ.IsSigma n →
    ∀ v : Fin p → M, FormulaColoring θ v (bound a k) k →
      ∃ c : M, ∃ i < k, FormulaHomogeneousSequence θ v a (bound a k) c i

theorem ModelsFRTBound.toScheme {r n : ℕ} {bound : M → M → M}
    (h : ModelsFRTBound r n M bound) : ModelsFRT r n M :=
  fun θ hθ k hk a ↦ ⟨bound a k, fun v hv ↦ h a k hk θ hθ v hv⟩

theorem CodedHomogeneousSequence.to_formula {r p : ℕ}
    {F : (Fin r → M) → M} {θ : FOFormula (p + r + 1)}
    {v : Fin p → M} {a b c i : M}
    (h : CodedHomogeneousSequence r F b a c i)
    (hagree : ∀ x : Fin r → M, StrictMono x → (∀ t, x t < b) →
      FOHolds θ (Fin.snoc (Fin.append v x) (F x))) :
    FormulaHomogeneousSequence θ v a b c i := by
  obtain ⟨hc, hbound, hinc, hhom⟩ := h
  refine ⟨hc, hbound, hinc, fun j hj hja ↦ ?_⟩
  have htuple : StrictMono (fun t ↦ seqAt b c (j t)) :=
    fun t u htu ↦ hinc (j t) (j u) (hj htu) (hja u)
  have hθ := hagree (fun t ↦ seqAt b c (j t)) htuple
    (fun t ↦ hbound (j t) (hja t))
  simpa only [hhom j hj hja] using hθ

end Pigeonhole_Principle
