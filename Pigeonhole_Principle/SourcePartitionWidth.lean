module

public import Pigeonhole_Principle.SourcePartitionVerifiedMasks
public import Pigeonhole_Principle.SourcePartitionProfiles
public import Pigeonhole_Principle.PartitionCutoffCoding

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

variable {M : Type*} [ExpArith M]

theorem partition_total {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d : M) (hs : 2 ≤ s)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    (partition γ hγ hI0 s d hs).Total := system_total γ hγ hI0 s d hG

theorem widthAtMost {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (s d : M) (hs : 2 ≤ s)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    (partition γ hγ hI0 s d hs).WidthAtMost (exp2 d) := by
  intro B
  obtain ⟨J, _hJ, hJs, hcardJ⟩ := exists_verifiedMask γ hγ hI s d B hG
  obtain ⟨A, hA⟩ := (partition γ hγ hI0 s d hs).exists_cutoff_class_representatives hI B
  refine ⟨A, hA, ?_⟩
  apply le_trans (class_representatives_card_le_profiles hI0 s (exp2 s) J hA ?_)
    (exp2_mono hcardJ)
  intro x hx y hy
  change (system γ hγ hI0 s d).Cutoff B x y ↔ _
  rw [cutoff_iff γ hγ hI0 s d B hx hy]
  constructor
  · intro h j hj hJj
    exact h j ((hJs j hj).mp hJj)
  · intro h j hj
    exact h j hj.1 ((hJs j hj.1).mpr hj)

end Pigeonhole_Principle.SourcePartition
