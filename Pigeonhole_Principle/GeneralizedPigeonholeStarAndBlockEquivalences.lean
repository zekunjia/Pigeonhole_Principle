module

public import Pigeonhole_Principle.BlockBoundsFromGeneralizedPigeonhole
public import Pigeonhole_Principle.GeneralizedPigeonholeFromStars

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem modelsGPHP_of_restrictedStar_of_pos (hn : 0 < n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (hS : ModelsRestrictedStar n M hI0) : ModelsGPHP (n + 1) M := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k => exact modelsGPHP_of_restrictedStar hI hI0 hS

theorem modelsGPHP_iff_block (hn : 0 < n) (hI : ModelsFirstOrderISigma n M) :
    ModelsGPHP (n + 1) M ↔ ModelsBlock n M := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact ⟨modelsBlock_of_gphp hI, fun h ↦
    modelsGPHP_of_restrictedStar_of_pos hn hI hI0 (ModelsStar.restricted hI0 (ModelsBlock.star hI0 h))⟩

theorem modelsGPHP_iff_star (hn : 0 < n) (hI : ModelsFirstOrderISigma n M) :
    ModelsGPHP (n + 1) M ↔ ModelsStar n M := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact ⟨fun h ↦ ModelsBlock.star hI0 (modelsBlock_of_gphp hI h), fun h ↦
    modelsGPHP_of_restrictedStar_of_pos hn hI hI0 (ModelsStar.restricted hI0 h)⟩

theorem modelsGPHP_iff_restrictedBlock (hn : 0 < n) (hI : ModelsFirstOrderISigma n M)
    (hI0 : ModelsISigma 0 M ∅) :
    ModelsGPHP (n + 1) M ↔ ModelsRestrictedBlock n M hI0 :=
  ⟨fun h ↦ ModelsBlock.restricted hI0 (modelsBlock_of_gphp hI h), fun h ↦
    modelsGPHP_of_restrictedStar_of_pos hn hI hI0 (ModelsRestrictedBlock.star hI0 h)⟩

theorem modelsGPHP_iff_restrictedStar (hn : 0 < n) (hI : ModelsFirstOrderISigma n M)
    (hI0 : ModelsISigma 0 M ∅) :
    ModelsGPHP (n + 1) M ↔ ModelsRestrictedStar n M hI0 :=
  ⟨fun h ↦ ModelsStar.restricted hI0 (ModelsBlock.star hI0 (modelsBlock_of_gphp hI h)),
    modelsGPHP_of_restrictedStar_of_pos hn hI hI0⟩

/-- Generalized pigeonhole is equivalent to each of two conditions for definable pair
colorings without large coded homogeneous sets. In the first, large oriented sets contain
a vertex with outgoing edges whose color witnesses have no common bound. The second gives
a simultaneous condition on disjoint blocks. -/
theorem generalizedPigeonhole_iff_star_and_block_schemes (hn : 0 < n) (hI : ModelsFirstOrderISigma n M) :
    let hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    (ModelsGPHP (n + 1) M ↔ ModelsBlock n M) ∧
    (ModelsGPHP (n + 1) M ↔ ModelsStar n M) ∧
    (ModelsGPHP (n + 1) M ↔ ModelsRestrictedBlock n M hI0) ∧
    (ModelsGPHP (n + 1) M ↔ ModelsRestrictedStar n M hI0) := by
  dsimp only
  exact ⟨modelsGPHP_iff_block hn hI, modelsGPHP_iff_star hn hI,
    modelsGPHP_iff_restrictedBlock hn hI _, modelsGPHP_iff_restrictedStar hn hI _⟩

end Pigeonhole_Principle
