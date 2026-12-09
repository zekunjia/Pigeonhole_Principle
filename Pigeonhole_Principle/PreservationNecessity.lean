module

public import Pigeonhole_Principle.ConcentrationDescent
public import Pigeonhole_Principle.ConcentrationResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]
  {e : M → N}

theorem concentration_of_total_in_weakPigeonhole_extension
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hW : ModelsWPHP (n + 2) N)
    (S : WitnessSystem (n + 1) M) (hTotal : (S.map he).Total) :
    S.HalfConcentrated ∧ S.Concentrated ∧ S.RowHalfConcentrated ∧ S.RowConcentrated := by
  have ht : (S.map he).RowConcentrated :=
    (wphp_iff_allTotalRowConcentrated hN).mp hW (S.map he) hTotal
  have hs := WitnessSystem.RowConcentrated.of_map he hM hN S ht
  have hc := hs.concentrated ((modelsFirstOrderISigma_iff 0 M).mp hM.zero)
  exact ⟨hc.halfConcentrated, hc, hs.rowHalfConcentrated, hs⟩

namespace WitnessSystem

def HasTotalWPHPExtension (S : WitnessSystem (n + 1) M) : Prop :=
  ∃ (N : Type u) (arith : ExpArith N),
    letI := arith
    ∃ (e : M → N) (he : IsSigmaElementary (n + 2) e),
      ModelsFirstOrderISigma (n + 1) N ∧ ModelsWPHP (n + 2) N ∧ (S.map he).Total

theorem HasTotalWPHPExtension.concentrated
    (hM : ModelsFirstOrderISigma (n + 1) M)
    {S : WitnessSystem (n + 1) M} (h : S.HasTotalWPHPExtension) :
    S.HalfConcentrated ∧ S.Concentrated ∧ S.RowHalfConcentrated ∧ S.RowConcentrated := by
  obtain ⟨N, arith, e, he, hN, hW, hTotal⟩ := h
  let _ : ExpArith N := arith
  exact concentration_of_total_in_weakPigeonhole_extension hM hN he hW S hTotal

end WitnessSystem

theorem concentration_of_individually_preservable_systems
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (systems : Set (WitnessSystem (n + 1) M))
    (h : ∀ S ∈ systems, S.HasTotalWPHPExtension) :
    ∀ S ∈ systems,
      S.HalfConcentrated ∧ S.Concentrated ∧ S.RowHalfConcentrated ∧ S.RowConcentrated :=
  fun S hS ↦ (h S hS).concentrated hM

theorem not_total_in_extension_of_not_half_concentrated
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hW : ModelsWPHP (n + 2) N)
    (S : WitnessSystem (n + 1) M) (hnot : ¬ S.HalfConcentrated) :
    ¬ (S.map he).Total :=
  fun ht ↦ hnot (concentration_of_total_in_weakPigeonhole_extension hM hN he hW S ht).1

theorem exists_element_without_witness_of_not_half_concentrated
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hW : ModelsWPHP (n + 2) N)
    (S : WitnessSystem (n + 1) M) (hnot : ¬ S.HalfConcentrated) :
    ∃ x : N, (S.map he).Mem x ∧ ∀ z : N, ¬ (S.map he).Rel x z := by
  have h := not_total_in_extension_of_not_half_concentrated hM hN he hW S hnot
  unfold WitnessSystem.Total at h
  push Not at h
  exact h

theorem exists_new_element_without_witness_of_not_half_concentrated
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hW : ModelsWPHP (n + 2) N)
    (S : WitnessSystem (n + 1) M) (hTotal : S.Total)
    (hnot : ¬ S.HalfConcentrated) :
    ∃ x : N, (S.map he).Mem x ∧ (∀ z : N, ¬ (S.map he).Rel x z) ∧
      x ∉ Set.range e := by
  obtain ⟨x, hx, hnone⟩ := exists_element_without_witness_of_not_half_concentrated hM hN he hW S hnot
  refine ⟨x, hx, hnone, ?_⟩
  rintro ⟨y, rfl⟩
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  obtain ⟨z, hz⟩ := hTotal y ((S.mem_map_iff he hM0 hN0 y).mpr hx)
  exact hnone (e z) ((S.rel_map_iff he (Nat.le_succ (n + 1)) y z).mp hz)

theorem not_hasTotalWPHPExtension_of_not_half
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (S : WitnessSystem (n + 1) M) (hnot : ¬ S.HalfConcentrated) :
    ¬ S.HasTotalWPHPExtension := fun h ↦ hnot (h.concentrated hM).1

end Pigeonhole_Principle
