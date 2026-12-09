module

public import Pigeonhole_Principle.StageExtension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}

theorem isStage_of_elementary_embedding (hM : ModelsFirstOrderISigma n M)
    (hN : ModelsFirstOrderISigma n N) (he : IsSigmaElementary (n + 1) e)
    (S : WitnessSystem n M) {W D : M} (hD : S.IsStage W D) :
    (S.map he).IsStage (e W) (e D) :=
  hD.map he hM ((modelsFirstOrderISigma_iff 0 N).mp hN.zero)

theorem stage_members_of_elementary_embedding (hM : ModelsFirstOrderISigma n M)
    (hN : ModelsFirstOrderISigma n N) (he : IsSigmaElementary (n + 1) e)
    (S : WitnessSystem n M) {W D : M} (hD : S.IsStage W D) :
    {x : N | x < e S.bound ∧ bitM (e D) x = 1} =
      {x : N | (S.map he).Mem x ∧ ∃ z < e W, (S.map he).Rel x z} := by
  have htarget := isStage_of_elementary_embedding hM hN he S hD
  ext x
  change (x < e S.bound ∧ bitM (e D) x = 1) ↔
    ((S.map he).Mem x ∧ ∃ z < e W, (S.map he).Rel x z)
  constructor
  · rintro ⟨hx, hbit⟩
    obtain ⟨hmem, hw⟩ := (htarget.2 x hx).mp hbit
    exact ⟨⟨hx, hmem⟩, hw⟩
  · rintro ⟨⟨hx, hmem⟩, hw⟩
    exact ⟨hx, (htarget.2 x hx).mpr ⟨hmem, hw⟩⟩

theorem isStage_iff_isStage_map (hM : ModelsFirstOrderISigma n M)
    (hN : ModelsFirstOrderISigma n N) (he : IsSigmaElementary (n + 1) e)
    (S : WitnessSystem n M) (W D : M) :
    S.IsStage W D ↔ (S.map he).IsStage (e W) (e D) :=
  S.isStage_map_iff he hM ((modelsFirstOrderISigma_iff 0 N).mp hN.zero) W D

theorem isRemaining_iff_isRemaining_map (hM : ModelsFirstOrderISigma n M)
    (hN : ModelsFirstOrderISigma n N) (he : IsSigmaElementary (n + 1) e)
    (S : WitnessSystem n M) (W E : M) :
    S.IsRemaining W E ↔ (S.map he).IsRemaining (e W) (e E) :=
  S.isRemaining_map_iff he hM ((modelsFirstOrderISigma_iff 0 N).mp hN.zero) W E

end Pigeonhole_Principle
