module

public import Pigeonhole_Principle.CountableChainLogic
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace ArithmeticChain

variable {k : ℕ} (C : ArithmeticChain.{u} k)

def IsEndChain : Prop :=
  ∀ i j (hij : i ≤ j) (x : C.Model i) (y : C.Model j),
    y ≤ C.transition i j hij x → ∃ z, C.transition i j hij z = y

theorem of_initial (hE : C.IsEndChain) (i : ℕ)
    (x : C.Model i) (y : C.Limit) (hy : y ≤ C.of i x) :
    ∃ z : C.Model i, C.of i z = y := by
  obtain ⟨j, hij, a, rfl⟩ := C.exists_of_above i y
  rw [← C.of_transition i j hij x, C.of_le_of] at hy
  obtain ⟨z, hz⟩ := hE i j hij x a hy
  refine ⟨z, ?_⟩
  rw [← C.of_transition i j hij z, hz]

theorem transition_lt_of_not_in_range (hE : C.IsEndChain)
    (i j : ℕ) (hij : i ≤ j) (y : C.Model j)
    (hy : ∀ z, C.transition i j hij z ≠ y) (x : C.Model i) :
    C.transition i j hij x < y := by
  by_contra h
  obtain ⟨z, hz⟩ := hE i j hij x y (le_of_not_gt h)
  exact hy z hz

theorem exists_bound_of_not_surjective (hE : C.IsEndChain) (i : ℕ)
    (hproper : ¬ Function.Surjective (C.transition i (i + 1) (Nat.le_succ i))) :
    ∃ y : C.Limit, ∀ x : C.Model i, C.of i x < y := by
  classical
  simp only [Function.Surjective, not_forall, not_exists] at hproper
  obtain ⟨y, hy⟩ := hproper
  refine ⟨C.of (i + 1) y, fun x ↦ ?_⟩
  rw [← C.of_transition i (i + 1) (Nat.le_succ i) x, C.of_lt_of]
  exact C.transition_lt_of_not_in_range hE i (i + 1) (Nat.le_succ i) y hy x

theorem exists_bound_of_cardinal_lt (hE : C.IsEndChain) (i : ℕ)
    (hcard : Cardinal.mk (C.Model i) < Cardinal.mk (C.Model (i + 1))) :
    ∃ y : C.Limit, ∀ x : C.Model i, C.of i x < y := by
  apply C.exists_bound_of_not_surjective hE i
  intro hsurj
  exact hcard.not_ge (Cardinal.mk_le_of_surjective hsurj)

theorem isEndChain_of_successor
    (hE : ∀ i (x : C.Model i) (y : C.Model (i + 1)),
      y ≤ C.transition i (i + 1) (Nat.le_succ i) x →
        ∃ z, C.transition i (i + 1) (Nat.le_succ i) z = y) : C.IsEndChain := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro x y _
    exact ⟨y, C.self i y⟩
  | succ j hij ih =>
    intro x y hy
    have hcomp (a : C.Model i) :
        C.transition i (j + 1) (Nat.le.step hij) a =
          C.transition j (j + 1) (Nat.le_succ j) (C.transition i j hij a) :=
      (C.comp i j (j + 1) hij (Nat.le_succ j) a).symm
    rw [hcomp] at hy
    obtain ⟨b, hb⟩ := hE j (C.transition i j hij x) y hy
    have hbx : b ≤ C.transition i j hij x :=
      (IsSigmaElementary.le_iff (C.elementary j (j + 1) (Nat.le_succ j)) _ _).mpr
        (by simpa only [hb] using hy)
    obtain ⟨a, ha⟩ := ih x b hbx
    refine ⟨a, ?_⟩
    rw [hcomp, ha, hb]

end ArithmeticChain

end Pigeonhole_Principle
