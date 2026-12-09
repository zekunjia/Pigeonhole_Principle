module

public import Pigeonhole_Principle.OracleBoundedComposition

@[expose] public section

namespace Pigeonhole_Principle

namespace OracleArithDefinable

variable {M : Type*} [ExpArith M] {Z : Set M} {n q : ℕ} {polarity : Bool}
    {P Q : (Fin q → M) → Prop}

theorem of_delta0 (hP : OracleDelta0Definable Z P) :
    OracleArithDefinable polarity n Z P := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, L2Formula.IsHier.of_isSigma0 hφ, heq⟩

theorem and_delta0 (hP : OracleArithDefinable polarity n Z P)
    (hQ : OracleDelta0Definable Z Q) :
    OracleArithDefinable polarity n Z (fun x ↦ P x ∧ Q x) := by
  obtain ⟨p₁, v₁, φ₁, hφ₁, heq₁⟩ := hP
  obtain ⟨p₂, v₂, φ₂, hφ₂, heq₂⟩ := hQ
  let ρ₁ : Fin (p₁ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.castAdd p₂ i)) (Fin.natAdd (p₁ + p₂))
  let ρ₂ : Fin (p₂ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.natAdd p₁ i)) (Fin.natAdd (p₁ + p₂))
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isHier_and_sigma0
    (hφ₁.substVars (fun j ↦ .var (ρ₁ j))) (φ₂.renameVars ρ₂) (hφ₂.renameVars ρ₂)
  refine ⟨p₁ + p₂, Fin.append v₁ v₂, ψ, hψ, fun x ↦ ?_⟩
  have hx₁ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₁ = Fin.append v₁ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hx₂ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₂ = Fin.append v₂ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  change ψ.Holds _ _ ↔ _
  rw [hψiff M]
  change (φ₁.renameVars ρ₁).Holds _ _ ∧ (φ₂.renameVars ρ₂).Holds _ _ ↔ _
  rw [L2Formula.holds_renameVars, L2Formula.holds_renameVars, hx₁, hx₂]
  exact and_congr (heq₁ x) (heq₂ x)

end OracleArithDefinable

namespace OracleSigmaDefinable

variable {M : Type*} [ExpArith M] {Z : Set M} {n q : ℕ}

theorem ex {P : (Fin (q + 1) → M) → Prop}
    (hP : OracleSigmaDefinable (n + 1) Z P) :
    OracleSigmaDefinable (n + 1) Z (fun x ↦ ∃ y : M, P (Fin.snoc x y)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  refine ⟨p, v, φ.ex, L2Formula.IsSigma.ex hφ, fun x ↦ ?_⟩
  rw [OracleHolds, L2Formula.holds_ex]
  refine exists_congr fun y ↦ ?_
  simpa only [Fin.append_snoc] using heq (Fin.snoc x y)

end OracleSigmaDefinable

namespace OraclePiDefinable

variable {M : Type*} [ExpArith M] {Z : Set M} {n q : ℕ}

theorem all {P : (Fin (q + 1) → M) → Prop}
    (hP : OraclePiDefinable (n + 1) Z P) :
    OraclePiDefinable (n + 1) Z (fun x ↦ ∀ y : M, P (Fin.snoc x y)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  refine ⟨p, v, φ.all, L2Formula.IsPi.all hφ, fun x ↦ ?_⟩
  rw [OracleHolds, L2Formula.holds_all]
  refine forall_congr' fun y ↦ ?_
  simpa only [Fin.append_snoc] using heq (Fin.snoc x y)

theorem sigma_succ {P : (Fin q → M) → Prop} (hP : OraclePiDefinable n Z P) :
    OracleSigmaDefinable (n + 1) Z P := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, L2Formula.IsSigma.of_isPi hφ, heq⟩

end OraclePiDefinable

end Pigeonhole_Principle
