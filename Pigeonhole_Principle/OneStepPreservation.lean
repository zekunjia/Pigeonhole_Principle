module

public import Pigeonhole_Principle.PreservationUltrafilter
public import Pigeonhole_Principle.UltrapowerConcentration
public import Pigeonhole_Principle.CodedUltrapowerInjection
public import Pigeonhole_Principle.PreservationSchedule

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M] [Countable M] {n : ℕ}

theorem exists_cut_preserving_ultrapower_step (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I)
    (task : InjectionTask n M) (hinj : task.IsInjection) :
    Nonempty (PreservingStep M cuts task) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  obtain ⟨A⟩ := exists_injectionStageFamily hM task.matrix task.isPi task.values task.bound hinj
  obtain ⟨U, havoid, hweight, hcut⟩ := exists_preservation_ultrafilter hM
    task.bound task.positive A.mask A.card_le A.mono cuts hcount hcuts
  let N := CodedUltrapower.Carrier (2 * task.bound) U hI0
  let e : M → N := CodedUltrapower.embed (2 * task.bound) U hI0
  have he : IsSigmaElementary (n + 2) e :=
    CodedUltrapower.embed_isSigmaElementary (2 * task.bound) U hI0 hM
  refine ⟨{
    Model := N
    arith := inferInstance
    countable := inferInstance
    induction := CodedUltrapower.modelsFirstOrderISigma (2 * task.bound) U hI0 hM
    embed := e
    elementary := he
    cofinal := ?_
    concentrated := ?_
    unfilled := ?_
    killed := ?_ }⟩
  · change IsCofinalMap e
    intro x
    obtain ⟨b, hb⟩ := CodedUltrapower.cofinal (2 * task.bound) U hI0 x
    exact ⟨b, hb.le⟩
  · change ∀ S : WitnessSystem (n + 1) M,
      S.RowConcentrated → (S.map he).RowConcentrated
    intro S hS
    exact CodedUltrapower.rowConcentrated_of_requirements
      (2 * task.bound) U hI0 hM S (hweight S hS)
  · change ∀ I ∈ cuts, LeavesCutUnfilled e I
    intro I hI
    exact CodedUltrapower.leavesCutUnfilled_of_requirements
      (2 * task.bound) U hI0 I (hcut I hI)
  · change task.IsInjection → (task.map he).Killed
    intro _
    exact CodedUltrapower.exists_missing_input task.bound U hI0 hM
      task.matrix task.isPi task.values A havoid

theorem preservingStepExists (n : ℕ) : PreservingStepExists.{u} n := by
  intro M _ _ hM cuts hcount hcuts task
  classical
  by_cases hinj : task.IsInjection
  · exact exists_cut_preserving_ultrapower_step hM cuts hcount hcuts task hinj
  · exact ⟨PreservingStep.identity hM cuts task hinj⟩

end Pigeonhole_Principle
