module

public import Pigeonhole_Principle.RobustArrays
public import Pigeonhole_Principle.ArithDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem PiDefinable.exists_totalWitnessRow {n : ℕ} {R : (Fin 2 → M) → Prop}
    (hR : PiDefinable n R) (hI : ModelsFirstOrderISigma (n + 1) M)
    (a : M) (htotal : ∀ x < a, ∃ y, R ![x, y]) :
    ∃ Z, ∀ x < a, R ![x, rowAt Z x] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨p, v, φ, hφ, hsem⟩ := hR
  have hev (x y : M) : FOHolds φ (Fin.snoc (Fin.snoc v x) y) ↔ R ![x, y] := by
    simpa only [append_two] using hsem ![x, y]
  obtain ⟨K, c, A, _hA, hbit, hrow⟩ := exists_bitmask_and_witnesses_of_pi
    ((modelsFirstOrderISigma_iff (n + 1) M).mp hI) φ hφ v (emptySetAssignment M)
    (fun j ↦ j.elim0) a
  refine ⟨mPair K c, fun x hx ↦ ?_⟩
  rw [rowAt_pair hI0]
  apply (hev x _).mp
  apply hrow x hx
  apply (hbit x hx).mpr
  obtain ⟨y, hy⟩ := htotal x hx
  exact ⟨y, (hev x y).mpr hy⟩

theorem exists_arrayWitnessList_of_pointwise {n : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (Φ : FOFormula 3) (hΦ : Φ.IsPi n) (p h L W A : M)
    (htotal : ∀ π, SelectedPairProduct h L W π → ∃ z, FOHolds Φ ![z, rowAt A π, p]) :
    ∃ Z, ArrayWitnessList Φ p h L W A Z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hp : PiDefinable n (fun v : Fin 2 → M ↦ FOHolds Φ ![v 1, rowAt A (v 0), p]) := by
    refine ((PiDefinable.of_formula Φ hΦ).comp
      ![fun v : Fin 2 → M ↦ v 1, fun v ↦ rowAt A (v 0), fun _ ↦ p]
      (by intro i; fin_cases i
          · exact .var 1
          · exact .rowAt hI0 (.const A) (.var 0)
          · exact .const p)).congr (fun v ↦ ?_)
    exact Φ.holds_congr (by intro i; fin_cases i <;> rfl) (fun _ ↦ rfl)
  have hs : Delta0Definable (fun v : Fin 2 → M ↦ SelectedPairProduct h L W (v 0)) :=
    (delta0_selectedPairProduct hI0).comp
      ![fun _ ↦ h, fun _ ↦ L, fun _ ↦ W, fun v ↦ v 0]
      (by intro i; fin_cases i <;> first | exact .const _ | exact .var 0)
  obtain ⟨Z, hZ⟩ := (hp.guard_delta0 hs).exists_totalWitnessRow hI
    (pairProductBound h L) (by
      intro π _hπ
      by_cases hsπ : SelectedPairProduct h L W π
      · obtain ⟨z, hz⟩ := htotal π hsπ
        exact ⟨z, fun _ ↦ hz⟩
      · exact ⟨0, fun hh ↦ (hsπ hh).elim⟩)
  exact ⟨Z, fun π hπ ↦ hZ π hπ.1.1 hπ⟩

end Pigeonhole_Principle
