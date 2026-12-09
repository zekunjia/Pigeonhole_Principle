module

public import Pigeonhole_Principle.OracleConcentration

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

variable {M : Type*} [ExpArith M] {Z A : Set M}

private theorem sigmaTwoSub (hi : ModelsOracleISigma 1 M Z) {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma 2) (S : Fin k → Set M) (hS : ∀ j, OracleDeltaOneSet Z (S j)) :
    OracleSigmaDefinable 2 Z (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h =>
    obtain ⟨p,a,ψ,hψ,h⟩ := oracleDeltaOne_pi_formula hi h S hS
    exact ⟨p,a,ψ,L2Formula.IsSigma.of_isPi hψ,h⟩
  | ex _ ih => exact (ih S hS).ex.congr (fun _ ↦ (L2Formula.holds_ex _ _ _).symm)

private theorem piTwoSub (hi : ModelsOracleISigma 1 M Z) {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsPi 2) (S : Fin k → Set M) (hS : ∀ j, OracleDeltaOneSet Z (S j)) :
    OraclePiDefinable 2 Z (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h =>
    obtain ⟨p,a,ψ,hψ,h⟩ := oracleDeltaOne_sigma_formula hi h S hS
    exact ⟨p,a,ψ,L2Formula.IsPi.of_isSigma hψ,h⟩
  | all _ ih => exact (ih S hS).all.congr (fun _ ↦ (L2Formula.holds_all _ _ _).symm)

private theorem specializeSigma {p q : ℕ} {P : (Fin (p + q) → M) → Prop}
    (hP : OracleSigmaDefinable 2 Z P) (a : Fin p → M) :
    OracleSigmaDefinable 2 Z (fun v ↦ P (Fin.append a v)) := by
  let f : Fin (p + q) → (Fin q → M) → M :=
    Fin.addCases (fun j ↦ fun _ ↦ a j) (fun j ↦ fun v ↦ v j)
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [f, Fin.addCases_left] using Delta0Function.const (n := q) (a i)
    · simpa only [f, Fin.addCases_right] using Delta0Function.var (M := M) i
  exact (hP.comp f hf).congr (fun v ↦ by
    have henv : (fun j ↦ f j v) = Fin.append a v := by
      ext j
      exact Fin.addCases (fun _ ↦ by simp [f]) (fun _ ↦ by simp [f]) j
    rw [henv])

private theorem specializePi {p q : ℕ} {P : (Fin (p + q) → M) → Prop}
    (hP : OraclePiDefinable 2 Z P) (a : Fin p → M) :
    OraclePiDefinable 2 Z (fun v ↦ P (Fin.append a v)) := by
  let f : Fin (p + q) → (Fin q → M) → M :=
    Fin.addCases (fun j ↦ fun _ ↦ a j) (fun j ↦ fun v ↦ v j)
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [f, Fin.addCases_left] using Delta0Function.const (n := q) (a i)
    · simpa only [f, Fin.addCases_right] using Delta0Function.var (M := M) i
  exact (hP.comp f hf).congr (fun v ↦ by
    have henv : (fun j ↦ f j v) = Fin.append a v := by
      ext j
      exact Fin.addCases (fun _ ↦ by simp [f]) (fun _ ↦ by simp [f]) j
    rw [henv])

theorem sigmaTwo_changeOracle (hi : ModelsOracleISigma 1 M Z) (hA : OracleDeltaOneSet Z A)
    {q : ℕ} {P : (Fin q → M) → Prop} (h : OracleSigmaDefinable 2 A P) : OracleSigmaDefinable 2 Z P := by
  obtain ⟨p,a,φ,hφ,h⟩ := h
  have t := sigmaTwoSub hi hφ ![A] (by intro j; fin_cases j; exact hA)
  exact (specializeSigma t a).congr h

theorem piTwo_changeOracle (hi : ModelsOracleISigma 1 M Z) (hA : OracleDeltaOneSet Z A)
    {q : ℕ} {P : (Fin q → M) → Prop} (h : OraclePiDefinable 2 A P) : OraclePiDefinable 2 Z P := by
  obtain ⟨p,a,φ,hφ,h⟩ := h
  have t := piTwoSub hi hφ ![A] (by intro j; fin_cases j; exact hA)
  exact (specializePi t a).congr h

end Pigeonhole_Principle.HalfMeasureTrees
