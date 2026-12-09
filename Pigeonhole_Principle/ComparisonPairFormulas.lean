module

public import Pigeonhole_Principle.ComparisonPredicates
public import Pigeonhole_Principle.UniformBoundedClosure
public import Pigeonhole_Principle.TableSupportFormulas
public import Pigeonhole_Principle.PrenexClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace ComparisonFormula

theorem exists_pairMatrix {n p m : ℕ} (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (σ : Fin p → L2Term m) (tx ty tz : L2Term m) :
    ∃ ψ : FOFormula m, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin m → M),
        FOHolds ψ v ↔ FOHolds ρ (Fin.snoc (Fin.snoc
          (fun j ↦ (σ j).eval v) (mPair (tx.eval v) (ty.eval v))) (tz.eval v)) := by
  let τ : Fin (p + 2) → L2Term (m + 1) :=
    Fin.snoc (Fin.snoc (fun j ↦ (σ j).lift) (.var (Fin.last m))) tz.lift
  let guard : FOFormula (m + 1) :=
    mPairEqFormula tx.lift ty.lift (.var (Fin.last m))
  obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_imp_sigma0.{u}
    (hρ.substVars τ) guard (isSigma0_mPairEqFormula _ _ _)
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_boundedAll_lt.{u}
    (pairPolynomialBoundTerm tx ty) hχ
  refine ⟨ψ, hψ, fun M _ hI0 v ↦ ?_⟩
  have hvec (q : M) : (fun j ↦ (τ j).eval (Fin.snoc v q)) =
      Fin.snoc (Fin.snoc (fun j ↦ (σ j).eval v) q) (tz.eval v) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [τ]
    | cast j => cases j using Fin.lastCases <;> simp [τ]
  change ψ.Holds v (emptySetAssignment M) ↔ _
  simp_rw [hψiff M, hχiff M]
  simp only [guard, holds_mPairEqFormula_iff hI0, L2Formula.holds_substVars,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, hvec]
  constructor
  · intro h
    exact h _ (by rw [eval_pairPolynomialBoundTerm]
                  exact lt_of_le_of_lt (mPair_le_polynomial hI0 _ _) (ExpArith.lt_add_one _)) rfl
  · intro h q _hq hq
    simpa only [← hq] using h

theorem exists_symmetricPairMatrix {n p m : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (σ : Fin p → L2Term m) (tx ty tz : L2Term m) :
    ∃ ψ : FOFormula m, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin m → M),
        FOHolds ψ v ↔ FOHolds ρ (Fin.snoc (Fin.snoc
          (fun j ↦ (σ j).eval v)
          (mPair (min (tx.eval v) (ty.eval v)) (max (tx.eval v) (ty.eval v))))
          (tz.eval v)) := by
  obtain ⟨χ₀, hχ₀, hχ₀iff⟩ := exists_pairMatrix.{u} ρ hρ σ tx ty tz
  obtain ⟨χ₁, hχ₁, hχ₁iff⟩ := exists_pairMatrix.{u} ρ hρ σ ty tx tz
  obtain ⟨η₀, hη₀, hη₀iff⟩ := exists_isPi_imp_sigma0.{u} hχ₀ (.le tx ty) (.le _ _)
  obtain ⟨η₁, hη₁, hη₁iff⟩ := exists_isPi_imp_sigma0.{u} hχ₁ (.le ty tx) (.le _ _)
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isPi_and.{u} hη₀ hη₁
  refine ⟨ψ, hψ, fun M _ hI0 v ↦ ?_⟩
  change ψ.Holds v (emptySetAssignment M) ↔ _
  rw [hψiff M, hη₀iff M, hη₁iff M]
  change ((tx.eval v ≤ ty.eval v → FOHolds χ₀ v) ∧
    (ty.eval v ≤ tx.eval v → FOHolds χ₁ v)) ↔ _
  rw [hχ₀iff M hI0, hχ₁iff M hI0]
  rcases le_total (tx.eval v) (ty.eval v) with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    constructor
    · exact fun h ↦ h.1 hxy
    · intro h
      exact ⟨fun _ ↦ h, fun hyx ↦ by simpa [le_antisymm hxy hyx] using h⟩
  · rw [min_eq_right hyx, max_eq_left hyx]
    constructor
    · exact fun h ↦ h.2 hyx
    · intro h
      exact ⟨fun hxy ↦ by simpa [le_antisymm hxy hyx] using h, fun _ ↦ h⟩

end ComparisonFormula

end Pigeonhole_Principle
