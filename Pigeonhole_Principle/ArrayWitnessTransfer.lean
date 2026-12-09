module

public import Pigeonhole_Principle.RobustArrayTransfer

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem IsSigmaElementary.arrayWitnessList_iff {n k : ℕ} {e : M → N}
    (he : IsSigmaElementary k e) (hn : n ≤ k)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (Φ : FOFormula 3) (hΦ : Φ.IsPi n) (p h L W a Z : M) :
    ArrayWitnessList Φ p h L W a Z ↔
      ArrayWitnessList Φ (e p) (e h) (e L) (e W) (e a) (e Z) := by
  obtain ⟨ψ, hψ, hψiff⟩ := exists_arrayWitnessListFormula.{u} Φ hΦ
  have henv : e ∘ ![p, h, L, W, a, Z] = ![e p, e h, e L, e W, e a, e Z] := by
    ext j
    fin_cases j <;> rfl
  have ht := he.pi_of_le hn hψ ![p, h, L, W, a, Z]
  rw [henv, hψiff M hM0, hψiff N hN0] at ht
  exact ht

end Pigeonhole_Principle
