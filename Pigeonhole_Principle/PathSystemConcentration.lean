module

public import Pigeonhole_Principle.PathSystems
public import Pigeonhole_Principle.ConcentrationTransport

@[expose] public section

namespace Pigeonhole_Principle.PathSystem

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem halfConcentrated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (g : M) (hdom : ∀ x, S.Mem x ↔ x < g)
    (hS : S.HalfConcentrated) : (system S hI0 g).HalfConcentrated := by
  apply WitnessSystem.halfConcentrated_of_bounded_witness_reduction hI S
    (system S hI0 g) mUnpair1 (Delta0Function.unpair1 hI0) _ _ hS
  · intro q hq
    obtain ⟨a, b, hab, hb, rfl⟩ := (system_mem_iff S hI0 g q).mp hq
    rw [mUnpair1_mPair hI0]
    exact (hdom a).mpr (lt_of_lt_of_le hab (lt_add_one_iff.mp hb))
  · intro B
    refine ⟨mPair g B + 1, ?_⟩
    intro q hq hh
    obtain ⟨a, b, hab, hb, rfl⟩ := (system_mem_iff S hI0 g q).mp hq
    simp only [mUnpair1_mPair hI0] at hh
    obtain ⟨w, hw, hr⟩ := hh
    have hag : a ≤ g := le_of_lt (lt_of_lt_of_le hab (lt_add_one_iff.mp hb))
    have hbound : mPair a w ≤ mPair g B :=
      (mPair_mono_left hI0 hag).trans (mPair_mono_right hI0 hw.le)
    exact ⟨mPair a w, lt_of_le_of_lt hbound (ExpArith.lt_add_one _),
      (system_rel_pair_iff S hI0 g a b a w).mpr ⟨hab, hb, le_rfl, hab, hr⟩⟩

theorem concentrated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (g : M) (hdom : ∀ x, S.Mem x ↔ x < g)
    (hS : S.HalfConcentrated) : (system S hI0 g).Concentrated :=
  (halfConcentrated S hI hI0 g hdom hS).concentrated hI0

end Pigeonhole_Principle.PathSystem
