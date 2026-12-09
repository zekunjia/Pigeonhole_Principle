module

public import Pigeonhole_Principle.ElementaryExtensionTheory
public import Pigeonhole_Principle.ArithDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def ModelsFirstOrderPA (M : Type u) [ExpArith M] : Prop :=
  ∀ {m : ℕ} (φ : FOFormula (m + 1)) (v : Fin m → M),
    FOHolds φ (Fin.snoc v 0) →
    (∀ x : M, FOHolds φ (Fin.snoc v x) → FOHolds φ (Fin.snoc v (x + 1))) →
      ∀ x : M, FOHolds φ (Fin.snoc v x)

theorem ModelsFirstOrderPA.isSigma (hPA : ModelsFirstOrderPA M) (n : ℕ) :
    ModelsFirstOrderISigma n M := fun φ _hφ ↦ hPA φ

theorem ModelsFirstOrderPA.isSigma0 (hPA : ModelsFirstOrderPA M) :
    ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp (hPA.isSigma 0)

theorem modelsFirstOrderPA_nat : ModelsFirstOrderPA ℕ := by
  intro m φ v h0 hs x
  exact Nat.rec h0 hs x

theorem ElementaryExtension.modelsFirstOrderPA (U : Ultrafilter M)
    (hPA : ModelsFirstOrderPA M) : ModelsFirstOrderPA (ElementaryExtension.Carrier U) := by
  intro m φ v h0 hs x
  have hsource (w : Fin m → M) : FOHolds (inductionInstance φ) w :=
    (holds_inductionInstance_iff φ w).mpr (hPA φ w)
  exact (holds_inductionInstance_iff φ v).mp
    (ElementaryExtension.all_valuations_transfer U (inductionInstance φ) hsource v) h0 hs x

def FirstOrderDefinable {q : ℕ} (P : (Fin q → M) → Prop) : Prop :=
  ∃ p : ℕ, ∃ v : Fin p → M, ∃ φ : FOFormula (p + q),
    ∀ x, FOHolds φ (Fin.append v x) ↔ P x

namespace FirstOrderDefinable

variable {q r : ℕ} {P Q : (Fin q → M) → Prop}

theorem of_formula (φ : FOFormula q) :
    FirstOrderDefinable (fun x : Fin q → M ↦ FOHolds φ x) := by
  refine ⟨0, Fin.elim0, φ.renameVars (Fin.natAdd 0), fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_renameVars]
  exact φ.holds_congr (fun i ↦ Fin.append_right _ _ i) (fun _ ↦ rfl)

theorem of_arith {polarity : Bool} {n : ℕ} (hP : ArithDefinable polarity n P) :
    FirstOrderDefinable P := by
  obtain ⟨p, v, φ, _hφ, heq⟩ := hP
  exact ⟨p, v, φ, heq⟩

theorem of_delta0 (hP : Delta0Definable P) : FirstOrderDefinable P := by
  obtain ⟨p, v, φ, _hφ, heq⟩ := hP
  exact ⟨p, v, φ, heq⟩

theorem congr (hP : FirstOrderDefinable P) (h : ∀ x, P x ↔ Q x) :
    FirstOrderDefinable Q := by
  obtain ⟨p, v, φ, heq⟩ := hP
  exact ⟨p, v, φ, fun x ↦ (heq x).trans (h x)⟩

theorem reindex (hP : FirstOrderDefinable P) (ρ : Fin q → Fin r) :
    FirstOrderDefinable (fun x ↦ P (x ∘ ρ)) := by
  obtain ⟨p, v, φ, heq⟩ := hP
  let ρ' : Fin (p + q) → Fin (p + r) :=
    Fin.addCases (Fin.castAdd r) (fun i ↦ Fin.natAdd p (ρ i))
  refine ⟨p, v, φ.renameVars ρ', fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_renameVars]
  have hx : Fin.append v x ∘ ρ' = Fin.append v (x ∘ ρ) := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ']) (fun j ↦ by simp [ρ']) i
  rw [hx]
  exact heq _

theorem specialize_last {P : (Fin (q + 1) → M) → Prop}
    (hP : FirstOrderDefinable P) (a : M) :
    FirstOrderDefinable (fun x ↦ P (Fin.snoc x a)) := by
  obtain ⟨p, v, φ, heq⟩ := hP
  let ρ : Fin (p + (q + 1)) → Fin ((p + 1) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q i.castSucc)
      (Fin.lastCases (Fin.castAdd q (Fin.last p)) (Fin.natAdd (p + 1)))
  refine ⟨p + 1, Fin.snoc v a, φ.renameVars ρ, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_renameVars]
  have hx : Fin.append (Fin.snoc v a) x ∘ ρ = Fin.append v (Fin.snoc x a) := by
    funext i
    refine Fin.addCases (fun j ↦ by simp [ρ]) (fun j ↦ ?_) i
    simp only [Function.comp_apply, ρ, Fin.addCases_right, Fin.append_right]
    cases j using Fin.lastCases <;> simp
  rw [hx]
  exact heq _

theorem not (hP : FirstOrderDefinable P) : FirstOrderDefinable (fun x ↦ ¬ P x) := by
  obtain ⟨p, v, φ, heq⟩ := hP
  exact ⟨p, v, φ.not, fun x ↦ (L2Formula.holds_not _ _ _).trans (not_congr (heq x))⟩

theorem and (hP : FirstOrderDefinable P) (hQ : FirstOrderDefinable Q) :
    FirstOrderDefinable (fun x ↦ P x ∧ Q x) := by
  obtain ⟨p₁, v₁, φ₁, heq₁⟩ := hP
  obtain ⟨p₂, v₂, φ₂, heq₂⟩ := hQ
  let ρ₁ : Fin (p₁ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.castAdd p₂ i)) (Fin.natAdd (p₁ + p₂))
  let ρ₂ : Fin (p₂ + q) → Fin ((p₁ + p₂) + q) :=
    Fin.addCases (fun i ↦ Fin.castAdd q (Fin.natAdd p₁ i)) (Fin.natAdd (p₁ + p₂))
  refine ⟨p₁ + p₂, Fin.append v₁ v₂, (φ₁.renameVars ρ₁).and (φ₂.renameVars ρ₂), fun x ↦ ?_⟩
  have hx₁ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₁ = Fin.append v₁ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hx₂ : Fin.append (Fin.append v₁ v₂) x ∘ ρ₂ = Fin.append v₂ x := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  simp only [FOHolds, L2Formula.holds_and, L2Formula.holds_renameVars, hx₁, hx₂, heq₁, heq₂]

theorem or (hP : FirstOrderDefinable P) (hQ : FirstOrderDefinable Q) :
    FirstOrderDefinable (fun x ↦ P x ∨ Q x) :=
  (hP.not.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem imp (hP : FirstOrderDefinable P) (hQ : FirstOrderDefinable Q) :
    FirstOrderDefinable (fun x ↦ P x → Q x) :=
  (hP.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem iff (hP : FirstOrderDefinable P) (hQ : FirstOrderDefinable Q) :
    FirstOrderDefinable (fun x ↦ P x ↔ Q x) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr (fun _ ↦ by tauto)

theorem ex {P : (Fin (q + 1) → M) → Prop} (hP : FirstOrderDefinable P) :
    FirstOrderDefinable (fun x ↦ ∃ y : M, P (Fin.snoc x y)) := by
  obtain ⟨p, v, φ, heq⟩ := hP
  refine ⟨p, v, φ.ex, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_ex]
  refine exists_congr fun y ↦ ?_
  simpa only [Fin.append_snoc] using heq (Fin.snoc x y)

theorem all {P : (Fin (q + 1) → M) → Prop} (hP : FirstOrderDefinable P) :
    FirstOrderDefinable (fun x ↦ ∀ y : M, P (Fin.snoc x y)) := by
  obtain ⟨p, v, φ, heq⟩ := hP
  refine ⟨p, v, φ.all, fun x ↦ ?_⟩
  rw [FOHolds, L2Formula.holds_all]
  refine forall_congr' fun y ↦ ?_
  simpa only [Fin.append_snoc] using heq (Fin.snoc x y)

theorem truth : FirstOrderDefinable (fun _ : Fin q → M ↦ True) :=
  of_delta0 Delta0Definable.truth

theorem falsity : FirstOrderDefinable (fun _ : Fin q → M ↦ False) :=
  of_delta0 Delta0Definable.falsity

theorem induction {P : (Fin 1 → M) → Prop} (hP : FirstOrderDefinable P)
    (hPA : ModelsFirstOrderPA M) (h0 : P ![0])
    (hstep : ∀ x : M, P ![x] → P ![x + 1]) : ∀ x : M, P ![x] := by
  obtain ⟨p, v, φ, heq⟩ := hP
  have hev (x : M) : FOHolds φ (Fin.snoc v x) ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  exact fun x ↦ (hev x).mp (hPA φ v ((hev 0).mpr h0)
    (fun y hy ↦ (hev (y + 1)).mpr (hstep y ((hev y).mp hy))) x)

end FirstOrderDefinable

end Pigeonhole_Principle
