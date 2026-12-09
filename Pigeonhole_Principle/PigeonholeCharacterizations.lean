module

public import Pigeonhole_Principle.ComparisonBoundsAndPigeonhole
public import Pigeonhole_Principle.GeneralizedPigeonholeStarAndBlockEquivalences

@[expose] public section

namespace Pigeonhole_Principle

variable {n : ℕ} {M : Type*} [ExpArith M]

/-- Bounds on homogeneous sequences in comparison colorings characterize weak pigeonhole and
collection. Generalized pigeonhole is characterized by outgoing edges whose color
witnesses have no common bound, both at individual vertices and on blocks. -/
theorem pigeonhole_characterizations_by_colorings (hn : 0 < n) (hI : ModelsFirstOrderISigma n M)
    (c : ℕ) (hc : 0 < c) :
    let hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    (ModelsRelativeComparisonBound n c M ↔ ModelsWPHP (n + 1) M) ∧
    ModelsHalfRelativeComparisonBound n c M ∧
    (ModelsSharpComparisonBound n M ↔ ModelsFirstOrderBSigma (n + 1) M) ∧
    (ModelsHalfSharpComparisonBound n M ↔ ModelsFirstOrderBSigma (n + 1) M) ∧
    (ModelsGPHP (n + 1) M ↔ ModelsBlock n M) ∧
    (ModelsGPHP (n + 1) M ↔ ModelsStar n M) ∧
    (ModelsGPHP (n + 1) M ↔ ModelsRestrictedBlock n M hI0) ∧
    (ModelsGPHP (n + 1) M ↔ ModelsRestrictedStar n M hI0) := by
  obtain ⟨hrel, hhalfrel, hsharp, hhalfsharp⟩ := comparison_bounds_characterize_weakPigeonhole_and_collection hI c hc
  obtain ⟨hblock, hstar, hblockstar, hstarstar⟩ := generalizedPigeonhole_iff_star_and_block_schemes hn hI
  exact ⟨hrel, hhalfrel, hsharp, hhalfsharp, hblock, hstar, hblockstar, hstarstar⟩

end Pigeonhole_Principle
