module

public import PaperLib.Logic.ReverseMathematics.SecondOrderModel

@[expose] public section

namespace Pigeonhole_Principle

abbrev FOFormula (m : ℕ) := L2Formula m 0

def emptySetAssignment (M : Type*) : Fin 0 → Set M := Fin.elim0

abbrev FOHolds {M : Type*} [ExpArith M] {m : ℕ}
    (φ : FOFormula m) (v : Fin m → M) : Prop :=
  φ.Holds v (emptySetAssignment M)

theorem setAssignment_eq_empty {M : Type*} (S : Fin 0 → Set M) :
    S = emptySetAssignment M := by
  funext i
  exact Fin.elim0 i

def ModelsFirstOrderISigma (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {m : ℕ} (φ : FOFormula (m + 1)), φ.IsSigma n →
    ∀ v : Fin m → M,
      FOHolds φ (Fin.snoc v 0) →
      (∀ x : M, FOHolds φ (Fin.snoc v x) → FOHolds φ (Fin.snoc v (x + 1))) →
      ∀ x : M, FOHolds φ (Fin.snoc v x)

def ModelsFirstOrderIPi (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {m : ℕ} (φ : FOFormula (m + 1)), φ.IsPi n →
    ∀ v : Fin m → M,
      FOHolds φ (Fin.snoc v 0) →
      (∀ x : M, FOHolds φ (Fin.snoc v x) → FOHolds φ (Fin.snoc v (x + 1))) →
      ∀ x : M, FOHolds φ (Fin.snoc v x)

def ModelsFirstOrderBSigma (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {m : ℕ} (φ : FOFormula (m + 2)), φ.IsSigma n →
    ∀ v : Fin m → M, ∀ a : M,
      (∀ x < a, ∃ y : M, FOHolds φ (Fin.snoc (Fin.snoc v x) y)) →
      ∃ b : M, ∀ x < a, ∃ y < b, FOHolds φ (Fin.snoc (Fin.snoc v x) y)

theorem modelsFirstOrderISigma_iff (n : ℕ) (M : Type*) [ExpArith M] :
    ModelsFirstOrderISigma n M ↔ ModelsISigma n M ∅ := by
  constructor
  · intro h m k φ hφ v S hS h0 hs x
    cases k with
    | zero =>
      have hS0 := setAssignment_eq_empty S
      subst S
      exact h φ hφ v h0 hs x
    | succ k =>
      have : False := by simpa using hS (0 : Fin (k + 1))
      exact this.elim
  · intro h m φ hφ v h0 hs x
    exact h φ hφ v (emptySetAssignment M) (fun j ↦ Fin.elim0 j) h0 hs x

theorem modelsFirstOrderIPi_iff (n : ℕ) (M : Type*) [ExpArith M] :
    ModelsFirstOrderIPi n M ↔ ModelsIPi n M ∅ := by
  constructor
  · intro h m k φ hφ v S hS h0 hs x
    cases k with
    | zero =>
      have hS0 := setAssignment_eq_empty S
      subst S
      exact h φ hφ v h0 hs x
    | succ k =>
      have : False := by simpa using hS (0 : Fin (k + 1))
      exact this.elim
  · intro h m φ hφ v h0 hs x
    exact h φ hφ v (emptySetAssignment M) (fun j ↦ Fin.elim0 j) h0 hs x

theorem modelsFirstOrderBSigma_iff (n : ℕ) (M : Type*) [ExpArith M] :
    ModelsFirstOrderBSigma n M ↔ ModelsBSigma n M ∅ := by
  constructor
  · intro h m k φ hφ v S hS a ht
    cases k with
    | zero =>
      have hS0 := setAssignment_eq_empty S
      subst S
      exact h φ hφ v a ht
    | succ k =>
      have : False := by simpa using hS (0 : Fin (k + 1))
      exact this.elim
  · intro h m φ hφ v a ht
    exact h φ hφ v (emptySetAssignment M) (fun j ↦ Fin.elim0 j) a ht

theorem ModelsFirstOrderISigma.zero {n : ℕ} {M : Type*} [ExpArith M]
    (h : ModelsFirstOrderISigma n M) : ModelsFirstOrderISigma 0 M :=
  fun φ hφ v h0 hs x ↦ h φ (.of_isSigma0 hφ) v h0 hs x

theorem modelsFirstOrderISigma_nat (n : ℕ) : ModelsFirstOrderISigma n ℕ :=
  (modelsFirstOrderISigma_iff n ℕ).mpr (modelsISigma_nat n ∅)

theorem firstOrderISigma_does_not_include_comprehension (n : ℕ) :
    ModelsFirstOrderISigma n ℕ ∧ ¬ ModelsDelta1CA ℕ ∅ :=
  ⟨modelsFirstOrderISigma_nat n, not_modelsDelta1CA_nat_empty⟩

end Pigeonhole_Principle
