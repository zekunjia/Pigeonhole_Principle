module

public import Pigeonhole_Principle.RamseyTowerBounds

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def TowerBudget (δ β : M) : Prop := ∀ m : ℕ, (m : M) * (δ + 1) ≤ β

theorem TowerBudget.loss_le {δ β : M} (h : TowerBudget δ β) : δ + 1 ≤ β := by
  simpa only [Nat.cast_one, one_mul] using h 1

theorem TowerBudget.nonstandard {δ β : M} (h : TowerBudget δ β) :
    ∀ m : ℕ, (m : M) < β := by
  intro m
  have hD : (1 : M) ≤ δ + 1 := le_add_self
  have hs : (m : M) + 1 ≤ β := by
    calc
      (m : M) + 1 = ((m + 1 : ℕ) : M) * 1 := by rw [Nat.cast_add_one, mul_one]
      _ ≤ ((m + 1 : ℕ) : M) * (δ + 1) := mul_le_mul_of_nonneg_left hD zero_le
      _ ≤ β := h (m + 1)
  exact add_one_le_iff.mp hs

theorem TowerBudget.drop {δ β : M} (h : TowerBudget δ β) :
    TowerBudget δ (subM β (δ + 1)) := by
  intro m
  have hb := h (m + 1)
  rw [Nat.cast_add_one, add_mul, one_mul] at hb
  have he := subM_add_cancel h.loss_le
  apply (add_le_add_iff_right (δ + 1)).mp
  rwa [he]

theorem TowerBudget.drop_add_loss {δ β : M} (h : TowerBudget δ β) :
    subM β (δ + 1) + (δ + 1) = β := subM_add_cancel h.loss_le

theorem TowerBudget.drop_add_one_le {δ β : M} (h : TowerBudget δ β) :
    subM β (δ + 1) + 1 ≤ β := by
  calc
    subM β (δ + 1) + 1 ≤ subM β (δ + 1) + (δ + 1) := add_le_add le_rfl le_add_self
    _ = β := h.drop_add_loss

theorem TowerBudget.drop_add_delta_le {δ β : M} (h : TowerBudget δ β) :
    δ + subM β (δ + 1) ≤ β := by
  calc
    δ + subM β (δ + 1) ≤ (δ + 1) + subM β (δ + 1) := add_le_add le_self_add le_rfl
    _ = β := add_subM_cancel h.loss_le

theorem TowerBudget.twStep_drop_le (hI1 : ModelsFirstOrderISigma 1 M)
    {δ β : M} (h : TowerBudget δ β) (x : M) :
    twStep (towerM hI1 (subM β (δ + 1)) x) ≤ towerM hI1 β x := by
  rw [← towerM_succ]
  exact towerM_mono_height hI1 h.drop_add_one_le x

theorem TowerBudget.tower_delta_drop_le (hI1 : ModelsFirstOrderISigma 1 M)
    {δ β : M} (h : TowerBudget δ β) (x : M) :
    towerM hI1 δ (towerM hI1 (subM β (δ + 1)) x) ≤ towerM hI1 β x := by
  rw [← towerM_add]
  exact towerM_mono_height hI1 h.drop_add_delta_le x

end Pigeonhole_Principle
