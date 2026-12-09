module

public import Pigeonhole_Principle.PreservationFromOneStep
public import Pigeonhole_Principle.OneStepPreservation

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

theorem half_concentration_equivalences
    (hM : ModelsFirstOrderISigma (n + 1) M) (S : WitnessSystem (n + 1) M) :
    (S.HalfConcentrated ↔ S.Concentrated) ∧
    (S.HalfConcentrated ↔ S.RowHalfConcentrated) ∧
    (S.HalfConcentrated ↔ S.RowConcentrated) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  exact ⟨⟨fun h ↦ h.concentrated hM0, fun h ↦ h.halfConcentrated⟩,
    ⟨fun h ↦ h.rowHalfConcentrated hM, fun h ↦ h.halfConcentrated hM0⟩,
    ⟨fun h ↦ (h.concentrated hM0).rowConcentrated hM,
      fun h ↦ (h.concentrated hM0).halfConcentrated⟩⟩

theorem individually_preservable_of_common_concentrated_extension
    {systems : Set (WitnessSystem (n + 1) M)} {cuts : Set (Set M)}
    (h : HasCommonConcentratedWPHPExtension systems cuts) :
    ∀ S ∈ systems, S.HasTotalWPHPExtension :=
  common_extension_implies_individual h

variable [Countable M]

noncomputable def preservationChain
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    ArithmeticChain.{u} (n + 2) :=
  PreservationSchedule.chain (preservingStepExists n) hcount hcuts hM

theorem preservationChain_model_zero
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    (preservationChain hM cuts hcount hcuts).Model 0 = M := rfl

theorem preservationChain_arith_zero
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    HEq ((preservationChain hM cuts hcount hcuts).arith 0) (inferInstance : ExpArith M) :=
  HEq.rfl

theorem exists_common_extension_of_half_concentrated_systems
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (systems : Set (WitnessSystem (n + 1) M))
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I)
    (hs : ∀ S ∈ systems, S.HalfConcentrated) :
    HasCommonConcentratedWPHPExtension systems cuts :=
  common_extension_from_oneStep (preservingStepExists n) hM cuts hcount hcuts systems hs

theorem exists_cut_preserving_ultrapower_tower
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    HasPreservationTower n M cuts :=
  preservation_tower_from_oneStep (preservingStepExists n) hM cuts hcount hcuts

/-- A family of witness systems can remain total in a common cofinal extension satisfying weak
pigeonhole exactly when each is half-concentrated. The extension can preserve
concentration and leave every cut in a prescribed countable family unfilled. -/
theorem concentration_iff_preservable_in_weakPigeonhole_extension
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (systems : Set (WitnessSystem (n + 1) M))
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    ((∀ S ∈ systems, S.HalfConcentrated) ↔
      ∀ S ∈ systems, S.HasTotalWPHPExtension) ∧
    ((∀ S ∈ systems, S.HalfConcentrated) ↔
      HasCommonConcentratedWPHPExtension systems cuts) ∧
    HasPreservationTower n M cuts :=
  preservation_equivalences_from_oneStep (preservingStepExists n) hM cuts hcount hcuts systems

end Pigeonhole_Principle
