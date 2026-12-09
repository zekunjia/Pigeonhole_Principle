module

public import Pigeonhole_Principle.GraphSystems
public import Pigeonhole_Principle.RankSupport
public import Pigeonhole_Principle.PathSystemWidth
public import Pigeonhole_Principle.PathSystemOrder

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem WitnessSystem.mem_iff_lt_of_full_card (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (hcard : cardMask S.bound S.code = S.bound)
    (x : M) : S.Mem x ↔ x < S.bound := by
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    rcases bitM_eq_zero_or_one hI0 S.code x with hz | ho
    · obtain ⟨A, _hA, hAc, hfull⟩ := exists_full_mask hI0 S.bound
      have hlt := cardMask_lt_of_proper_subset hI0 S.bound S.code A S.code_lt
        (fun y hy _ ↦ hfull y hy) x hx (hfull x hx) hz
      rw [hcard, hAc] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact ho

theorem exists_full_graphSystem_of_formulaInjection {p : ℕ}
    (hI : ModelsFirstOrderISigma n M) (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma (n + 1)) (v : Fin p → M) (a b : M)
    (hinj : FormulaInjection θ v a b) :
    ∃ S : WitnessSystem n M, S.bound = a ∧
      (∀ x : M, S.Mem x ↔ x < a) ∧ S.Total ∧
      ∀ W D : M, S.IsStage W D → cardMask S.bound D ≤ b := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨S, hB, hcard, hT, hbound, hinjective⟩ :=
    exists_graphSystem_of_formulaInjection hI0 θ hθ v a b hinj
  have hcard' : cardMask S.bound S.code = S.bound := hcard.trans hB.symm
  refine ⟨S, hB, fun x ↦ ?_, hT, fun _W _D hD ↦ ?_⟩
  · simpa only [hB] using S.mem_iff_lt_of_full_card hI0 hcard' x
  · exact stage_card_le_of_witness_injection hI S mUnpair1
      (Delta0Function.unpair1 hI0) b hbound hinjective hD

theorem exists_partition_of_interval_system
    (hI : ModelsFirstOrderISigma n M) (S : WitnessSystem n M)
    (g b : M) (hg : 0 < g) (hdom : ∀ x : M, S.Mem x ↔ x < g)
    (hT : S.Total) (hstage : ∀ W D : M, S.IsStage W D → cardMask S.bound D ≤ b) :
    ∃ P : PartitionSystem n M, P.size = g + 1 ∧ P.Total ∧
      P.WidthAtMost (b + 1) ∧ ∃ t : M, P.HomogeneousSequence (g + 1) t (g + 1) 0 := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let P := PathSystem.partition S hI0 g hg
  obtain ⟨t, hhom, _ht⟩ := PathSystem.exists_identity_homogeneous S hI hI0 g hg hdom hT
  exact ⟨P, rfl, PathSystem.system_total S hI0 g hdom hT,
    PathSystem.width_atMost S hI hI0 g b hg hdom hstage, t, hhom⟩

theorem exists_partition_of_formulaInjection {p : ℕ}
    (hI : ModelsFirstOrderISigma n M) (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma (n + 1)) (v : Fin p → M) (g b : M) (hg : 0 < g)
    (hinj : FormulaInjection θ v g b) :
    ∃ P : PartitionSystem n M, P.size = g + 1 ∧ P.Total ∧
      P.WidthAtMost (b + 1) ∧ ∃ t : M, P.HomogeneousSequence (g + 1) t (g + 1) 0 := by
  obtain ⟨S, _hB, hdom, hT, hstage⟩ :=
    exists_full_graphSystem_of_formulaInjection hI θ hθ v g b hinj
  exact exists_partition_of_interval_system hI S g b hg hdom hT hstage

end Pigeonhole_Principle
