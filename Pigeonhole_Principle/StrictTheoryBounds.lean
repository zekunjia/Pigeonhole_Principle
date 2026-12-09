module

public import Pigeonhole_Principle.FirstOrderTheoryBounds
public import Pigeonhole_Principle.Incomparability

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderComparison

theorem strict_brackets :
    (C ⊂ H ∧ H ⊂ W) ∧ (C ⊂ G ∧ G ⊂ W) := by
  obtain ⟨_,_,ngh,nhg⟩ := generalizedPigeonhole_randomness_incomparable
  exact ⟨⟨Set.ssubset_iff_subset_ne.mpr ⟨c_subset_h,fun e ↦ nhg (e ▸ c_subset_g)⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨h_subset_w,fun e ↦ ngh (e.symm ▸ g_subset_w)⟩⟩,
    ⟨Set.ssubset_iff_subset_ne.mpr ⟨c_subset_g,fun e ↦ ngh (e ▸ c_subset_h)⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨g_subset_w,fun e ↦ nhg (e.symm ▸ h_subset_w)⟩⟩⟩

theorem strict_theory_bounds_and_incomparability :
    (C ⊂ H ∧ H ⊂ W) ∧ (C ⊂ G ∧ G ⊂ W) ∧ (¬ H ⊆ G) ∧ (¬ G ⊆ H) ∧
      ¬ FirstOrderProof.WPHPTheory.{0} 2 ⊆ H :=
  ⟨strict_brackets.1,strict_brackets.2,generalizedPigeonhole_randomness_incomparable.2.2.2,g_not_subset_h,rca0_ran_does_not_prove_wphp⟩

end Pigeonhole_Principle.FirstOrderComparison
