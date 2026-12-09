module

public import Pigeonhole_Principle.HalfConcentration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem HalfConcentrated.rowHalfConcentrated {S : WitnessSystem n M}
    (hhalf : S.HalfConcentrated) (hI : ModelsFirstOrderISigma n M) :
    S.RowHalfConcentrated := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  intro K c hc L d hd hpos
  let μ := CodedWeight.ofRow hI0 S.bound S.code K c hc
  have htrace : μ.IsSumTrace L d := hd
  have hnorm := μ.sum_trace_endpoint hI0 htrace
  have hμpos : 0 < μ.norm := hnorm ▸ hpos
  obtain ⟨W, E, hE, hsmall⟩ := hhalf μ hμpos
  obtain ⟨H, J, e, hH, hsum, hend⟩ := S.exists_remaining_sum_trace hI μ hE
  refine ⟨W, H, J, e, hH, hsum, ?_⟩
  rw [hend, hnorm]
  exact hsmall

theorem RowHalfConcentrated.halfConcentrated {S : WitnessSystem n M}
    (hrow : S.RowHalfConcentrated) (hI0 : ModelsISigma 0 M ∅) :
    S.HalfConcentrated := by
  intro μ hpos
  obtain ⟨L, d, hd, hnorm⟩ := μ.exists_sum_trace hI0
  have hpos' : 0 < seqAt L d S.bound := hnorm.symm ▸ hpos
  obtain ⟨W, H, J, e, hH, hsum, hsmall⟩ :=
    hrow μ.width μ.row μ.row_lt L d hd hpos'
  obtain ⟨E, hE⟩ := S.weightedRemaining_of_remaining hI0 μ hH
  let ν := S.remainingWeight μ hH hE
  have hνtrace : ν.IsSumTrace J e := hsum
  have hend := ν.sum_trace_endpoint hI0 hνtrace
  change seqAt J e S.bound = cardMask μ.copyBound E at hend
  refine ⟨W, E, hE, ?_⟩
  rwa [hend, hnorm] at hsmall

theorem halfConcentrated_iff_rowHalfConcentrated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) :
    S.HalfConcentrated ↔ S.RowHalfConcentrated :=
  ⟨fun h ↦ h.rowHalfConcentrated hI,
    fun h ↦ h.halfConcentrated ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)⟩

end WitnessSystem

end Pigeonhole_Principle
