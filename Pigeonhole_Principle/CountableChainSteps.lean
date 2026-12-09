module

public import Pigeonhole_Principle.CountableChainPreservation

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace ArithmeticChain

variable {k : ℕ} (M : ℕ → Type u)
  (step : ∀ i, M i → M (i + 1))

def sequenceTransition (i j : ℕ) (h : i ≤ j) : M i → M j :=
  Nat.leRecOn h (fun {t} ↦ step t)

theorem sequenceTransition_self (i : ℕ) (x : M i) :
    sequenceTransition M step i i le_rfl x = x := by
  simp only [sequenceTransition, Nat.leRecOn_self]

theorem sequenceTransition_comp (i j l : ℕ) (hij : i ≤ j) (hjl : j ≤ l) (x : M i) :
    sequenceTransition M step j l hjl (sequenceTransition M step i j hij x) =
      sequenceTransition M step i l (hij.trans hjl) x := by
  simp only [sequenceTransition, Nat.leRecOn_trans hij hjl]

theorem sequenceTransition_succ (i j : ℕ) (hij : i ≤ j) :
    sequenceTransition M step i (j + 1) (Nat.le_succ_of_le hij) =
      step j ∘ sequenceTransition M step i j hij := by
  funext x
  simp only [sequenceTransition, Nat.leRecOn_succ hij, Function.comp_apply]

variable [∀ i, ExpArith (M i)] (he : ∀ i, IsSigmaElementary k (step i))

include he

theorem sequenceTransition_elementary (i j : ℕ) (h : i ≤ j) :
    IsSigmaElementary k (sequenceTransition M step i j h) := by
  induction j, h using Nat.le_induction with
  | base =>
    have hself : sequenceTransition M step i i le_rfl = id :=
      funext (sequenceTransition_self M step i)
    rw [hself]
    intro m φ hφ v
    rfl
  | succ j hij ih =>
    rw [sequenceTransition_succ M step i j hij]
    exact IsSigmaElementary.comp (he j) ih

def ofSequence : ArithmeticChain.{u} k where
  Model := M
  arith := fun _ ↦ inferInstance
  transition := sequenceTransition M step
  self := sequenceTransition_self M step
  comp := sequenceTransition_comp M step
  elementary := sequenceTransition_elementary M step he

theorem sequenceTransition_cofinal
    (hcof : ∀ i, IsCofinalMap (step i)) (i j : ℕ) (h : i ≤ j) :
    IsCofinalMap (sequenceTransition M step i j h) := by
  induction j, h using Nat.le_induction with
  | base =>
    intro x
    exact ⟨x, by rw [sequenceTransition_self]⟩
  | succ j hij ih =>
    rw [sequenceTransition_succ M step i j hij]
    exact ih.comp (hcof j) (IsSigmaElementary.strictMono (he j)).monotone

theorem sequenceTransition_concentrated {r : ℕ}
    (hconc : ∀ i (S : WitnessSystem r (M i)), S.RowConcentrated →
      (S.map (he i)).RowConcentrated)
    (i j : ℕ) (h : i ≤ j) (S : WitnessSystem r (M i)) (hS : S.RowConcentrated) :
    (S.map (sequenceTransition_elementary M step he i j h)).RowConcentrated := by
  induction j, h using Nat.le_induction with
  | base =>
    have heq : S.map (sequenceTransition_elementary M step he i i le_rfl) = S := by
      have hself : sequenceTransition M step i i le_rfl = id :=
        funext (sequenceTransition_self M step i)
      rw [S.map_congr _ (IsSigmaElementary.refl k) hself]
      cases S
      rfl
    exact heq.symm ▸ hS
  | succ j hij ih =>
    have hs := hconc j (S.map (sequenceTransition_elementary M step he i j hij)) ih
    rw [S.map_comp] at hs
    have heq := S.map_congr
      (IsSigmaElementary.comp (he j) (sequenceTransition_elementary M step he i j hij))
      (sequenceTransition_elementary M step he i (j + 1) (Nat.le_succ_of_le hij))
      (sequenceTransition_succ M step i j hij).symm
    exact heq ▸ hs

end ArithmeticChain

end Pigeonhole_Principle
