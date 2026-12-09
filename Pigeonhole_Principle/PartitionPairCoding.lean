module

public import Pigeonhole_Principle.DefinablePiecewise
public import Pigeonhole_Principle.UnpairDefinability
public import Pigeonhole_Principle.DefinablePairColoring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace Delta0Function

theorem min {q : ℕ} {f g : (Fin q → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ min (f v) (g v)) := by
  classical
  exact (Delta0Function.ite (hf.le hg) hf hg).congr (fun v ↦ by
    by_cases h : f v ≤ g v
    · simp only [ite_eq_left h, min_eq_left h]
    · simp only [ite_eq_right h, min_eq_right (le_of_not_ge h)])

theorem max {q : ℕ} {f g : (Fin q → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ max (f v) (g v)) := by
  classical
  exact (Delta0Function.ite (hf.le hg) hg hf).congr (fun v ↦ by
    by_cases h : f v ≤ g v
    · simp only [ite_eq_left h, max_eq_right h]
    · simp only [ite_eq_right h, max_eq_left (le_of_not_ge h)])

end Delta0Function

noncomputable def unorderedPair (x y : M) : M :=
  mPair (min x y) (max x y)

theorem unorderedPair_comm (x y : M) : unorderedPair x y = unorderedPair y x := by
  simp only [unorderedPair, min_comm, max_comm]

theorem unorderedPair_of_le {x y : M} (h : x ≤ y) :
    unorderedPair x y = mPair x y := by
  simp only [unorderedPair, min_eq_left h, max_eq_right h]

theorem unorderedPair_lt_bound (hI0 : ModelsISigma 0 M ∅)
    {s x y : M} (hx : x < s) (hy : y < s) :
    unorderedPair x y < pairIndexBound s :=
  mPair_lt_pairIndexBound hI0 (le_trans (min_le_left _ _) hx.le)
    (max_le hx.le hy.le)

theorem Delta0Function.unorderedPair {q : ℕ}
    (hI0 : ModelsISigma 0 M ∅) {f g : (Fin q → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ unorderedPair (f v) (g v)) :=
  Delta0Function.pair hI0 (hf.min hg) (hf.max hg)

end Pigeonhole_Principle
