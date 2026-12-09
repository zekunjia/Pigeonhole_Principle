module

public import Pigeonhole_Principle.PairLimitRamsey
public import Pigeonhole_Principle.PairLimitRobustness

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {A : Type u} [ExpArith A]

theorem towerBudget_of_nonstandard {δ : A} (hδ : ∀ m : ℕ, (m : A) < δ) :
    TowerBudget δ (δ * (δ + 1)) :=
  fun m ↦ mul_le_mul_of_nonneg_right (hδ m).le zero_le

theorem exists_pair_ramsey_robust_extension {n : ℕ} (hn : 1 ≤ n) [Countable A]
    (hA : ModelsFirstOrderISigma n A) (δ : A) (hδ : ∀ m : ℕ, (m : A) < δ) :
    ∃ (N : Type u) (_ : ExpArith N) (_ : Countable N)
      (hN : ModelsFirstOrderISigma n N) (e : A → N),
      IsSigmaElementary (n + 1) e ∧ IsCofinalMap e ∧ ModelsFRT 2 (n + 1) N ∧
        ∀ (Φ : FOFormula 3), Φ.IsPi n → ∀ p : A,
          RobustIn (hA.mono hn) id δ Φ p →
            RobustIn (hN.mono hn) e (e δ) Φ (e p) := by
  let β := δ * (δ + 1)
  have hβ : TowerBudget δ β := towerBudget_of_nonstandard hδ
  let C := PairSchedule.chain hn hA δ β hβ
  let : ∀ t, Countable (C.Model t) := fun t ↦ (PairSchedule.stage hn hA δ β hβ t).countable
  have hN : ModelsFirstOrderISigma n C.Limit := PairSchedule.limit_induction hn hA δ β hβ
  refine ⟨C.Limit, inferInstance, inferInstance, hN, C.of 0, C.of_elementary 0,
    C.of_cofinal (PairSchedule.transition_cofinal hn hA δ β hβ) 0,
    PairSchedule.limit_modelsFRT hn hA δ β hβ hδ, ?_⟩
  exact fun Φ hΦ p hp ↦ PairSchedule.limit_robust hn hA δ β hβ Φ hΦ p hp

end Pigeonhole_Principle
