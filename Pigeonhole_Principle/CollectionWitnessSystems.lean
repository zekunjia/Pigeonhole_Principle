module

public import Pigeonhole_Principle.CollectionCoding
public import Pigeonhole_Principle.StageExtension
public import Pigeonhole_Principle.CountableChainSteps

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace WitnessSystem

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]

theorem isStage_self_iff_bounded (S : WitnessSystem n M) (B : M) :
    S.IsStage B S.code ↔ ∀ x : M, S.Mem x → ∃ z < B, S.Rel x z := by
  constructor
  · intro h x hx
    exact ((h.2 x hx.1).mp hx.2).2
  · intro h
    refine ⟨S.code_lt, fun x hx ↦ ?_⟩
    exact ⟨fun hbit ↦ ⟨hbit, h x ⟨hx, hbit⟩⟩, And.left⟩

theorem isStage_self_iff_set_eq (S : WitnessSystem n M) (B : M) :
    S.IsStage B S.code ↔
      {x : M | S.Mem x} = {x : M | S.Mem x ∧ ∃ z < B, S.Rel x z} := by
  rw [S.isStage_self_iff_bounded B]
  constructor
  · intro h
    ext x
    exact ⟨fun hx ↦ ⟨hx, h x hx⟩, And.left⟩
  · intro h x hx
    have hx' : x ∈ {x : M | S.Mem x ∧ ∃ z < B, S.Rel x z} := h ▸ hx
    exact hx'.2

theorem Total.exists_uniform_bound (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M)
    (htotal : S.Total) : ∃ B : M, S.IsStage B S.code := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hmem : Delta0Definable (fun w : Fin 2 → M ↦ bitM S.code (w 0) = 1) :=
    (Delta0Function.bit hI0 (.const S.code) (.var 0)).eq (.const 1)
  have hR : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦
      bitM S.code (w 0) = 1 → S.Rel (w 0) (w 1)) :=
    (S.pi_relation.guard_delta0 hmem).sigma_succ
  obtain ⟨K, c, _hc, hrow⟩ := hR.codedChoice_of_collection hI hB S.bound (fun x hx ↦ by
    by_cases hbit : bitM S.code x = 1
    · obtain ⟨z, hz⟩ := htotal x ⟨hx, hbit⟩
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ (hbit h).elim⟩)
  refine ⟨exp2 K, (S.isStage_self_iff_bounded _).mpr ?_⟩
  intro x hx
  exact ⟨seqAt K c x, seqAt_lt hI0 K c x, hrow x hx.1 hx.2⟩

theorem total_map_iff_exists_full_stage
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N)
    (hB : ModelsFirstOrderBSigma (n + 1) N)
    {e : M → N} (he : IsSigmaElementary (n + 1) e) (hcof : IsCofinalMap e)
    (S : WitnessSystem n M) :
    (S.map he).Total ↔ ∃ B : M, S.IsStage B S.code := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  constructor
  · intro ht
    obtain ⟨W, hW⟩ := Total.exists_uniform_bound (S.map he) hN hB ht
    obtain ⟨B, hWB⟩ := hcof W
    have htarget : (S.map he).IsStage (e B) (e S.code) := by
      apply ((S.map he).isStage_self_iff_bounded (e B)).mpr
      intro x hx
      obtain ⟨z, hz, hrel⟩ := ((S.map he).isStage_self_iff_bounded W).mp hW x hx
      exact ⟨z, lt_of_lt_of_le hz hWB, hrel⟩
    exact ⟨B, IsStage.of_map he hM0 hN0 htarget⟩
  · rintro ⟨B, hstage⟩ x hx
    have htarget := hstage.map he hM hN0
    obtain ⟨z, _hz, hrel⟩ :=
      ((S.map he).isStage_self_iff_bounded (e B)).mp htarget x hx
    exact ⟨z, hrel⟩

theorem total_map_iff_source_bounded_witnesses
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N)
    (hB : ModelsFirstOrderBSigma (n + 1) N)
    {e : M → N} (he : IsSigmaElementary (n + 1) e) (hcof : IsCofinalMap e)
    (S : WitnessSystem n M) :
    (S.map he).Total ↔ ∃ B : M, ∀ x : M, S.Mem x → ∃ z < B, S.Rel x z :=
  (total_map_iff_exists_full_stage hM hN hB he hcof S).trans
    (exists_congr (S.isStage_self_iff_bounded))

theorem total_map_iff_source_set_eq_stage
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N)
    (hB : ModelsFirstOrderBSigma (n + 1) N)
    {e : M → N} (he : IsSigmaElementary (n + 1) e) (hcof : IsCofinalMap e)
    (S : WitnessSystem n M) :
    (S.map he).Total ↔ ∃ B : M,
      {x : M | S.Mem x} = {x : M | S.Mem x ∧ ∃ z < B, S.Rel x z} :=
  (total_map_iff_exists_full_stage hM hN hB he hcof S).trans
    (exists_congr (S.isStage_self_iff_set_eq))

end WitnessSystem

end Pigeonhole_Principle
