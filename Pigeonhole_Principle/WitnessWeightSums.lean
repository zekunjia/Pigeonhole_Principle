module

public import Pigeonhole_Principle.WeightedConcentration
public import Pigeonhole_Principle.CodedWeightSums
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

def CodedRowSum (B A K c L d : M) : Prop :=
  d < exp2 (L * (B + 1)) ∧ seqAt L d 0 = 0 ∧
    ∀ x < B, seqAt L d (x + 1) = seqAt L d x + bitM A x * seqAt K c x

theorem exists_codedRowSum (hI0 : ModelsISigma 0 M ∅) (B A K c : M)
    (hc : c < exp2 (K * B)) : ∃ L d : M, CodedRowSum B A K c L d := by
  obtain ⟨L, d, hd, _⟩ := (CodedWeight.ofRow hI0 B A K c hc).exists_sum_trace hI0
  exact ⟨L, d, hd⟩

theorem codedRowSum_endpoint_unique (hI0 : ModelsISigma 0 M ∅)
    {B A K c L d J e : M} (hd : CodedRowSum B A K c L d)
    (he : CodedRowSum B A K c J e) : seqAt L d B = seqAt J e B := by
  apply coded_trace_eq hI0 B L d J e _ _ B le_rfl
  · rw [hd.2.1, he.2.1]
  · intro x hx hsame
    rw [hd.2.2 x hx, he.2.2 x hx, hsame]

namespace CodedWeight

theorem isSumTrace_iff_codedRowSum {B A : M} (μ : CodedWeight B A) (L d : M) :
    μ.IsSumTrace L d ↔ CodedRowSum B A μ.width μ.row L d := Iff.rfl

end CodedWeight

namespace WitnessSystem

def remainingWeight (S : WitnessSystem n M) (μ : CodedWeight S.bound S.code)
    {W H E : M} (hH : S.IsRemaining W H) (hE : S.IsWeightedRemaining μ W E) :
    CodedWeight S.bound H := by
  refine ⟨μ.width, μ.row, μ.row_lt, E, hE.1, ?_⟩
  intro p hp
  rw [hE.2 p hp]
  constructor
  · rintro ⟨hcopy, hnot⟩
    obtain ⟨hx, hmem, hj⟩ := (μ.copies_spec p hp).mp hcopy
    exact ⟨hx, (hH.2 _ hx).mpr ⟨hmem, hnot⟩, hj⟩
  · rintro ⟨hx, hmem, hj⟩
    obtain ⟨hmem', hnot⟩ := (hH.2 _ hx).mp hmem
    exact ⟨(μ.copies_spec p hp).mpr ⟨hx, hmem', hj⟩, hnot⟩

theorem remainingWeight_value (S : WitnessSystem n M) (μ : CodedWeight S.bound S.code)
    {W H E : M} (hH : S.IsRemaining W H) (hE : S.IsWeightedRemaining μ W E) (x : M) :
    (S.remainingWeight μ hH hE).value x = μ.value x := rfl

theorem remainingWeight_norm (S : WitnessSystem n M) (μ : CodedWeight S.bound S.code)
    {W H E : M} (hH : S.IsRemaining W H) (hE : S.IsWeightedRemaining μ W E) :
    (S.remainingWeight μ hH hE).norm = cardMask μ.copyBound E := rfl

theorem weightedRemaining_of_remaining (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight S.bound S.code)
    {W H : M} (hH : S.IsRemaining W H) :
    ∃ E : M, S.IsWeightedRemaining μ W E := by
  have hpred : Delta0Definable (fun v : Fin 1 → M ↦
      bitM μ.copies (v 0) = 1 ∧ bitM H (mUnpair1 (v 0)) = 1) :=
    ((Delta0Function.bit hI0 (.const μ.copies) (.var 0)).eq (.const 1)).and
      ((Delta0Function.bit hI0 (.const H) (Delta0Function.unpair1 hI0)).eq (.const 1))
  obtain ⟨E, hE, hEs⟩ := hpred.exists_bitmask hI0 μ.copyBound
  simp only [Matrix.cons_val_zero] at hEs
  refine ⟨E, hE, fun p hp ↦ ?_⟩
  rw [hEs p hp]
  constructor
  · rintro ⟨hcopy, hmem⟩
    exact ⟨hcopy, ((hH.2 _ (μ.mem_owner hp hcopy).1).mp hmem).2⟩
  · rintro ⟨hcopy, hnot⟩
    obtain ⟨hx, hmem⟩ := μ.mem_owner hp hcopy
    exact ⟨hcopy, (hH.2 _ hx).mpr ⟨hmem, hnot⟩⟩

theorem exists_remaining_sum_trace (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (μ : CodedWeight S.bound S.code)
    {W E : M} (hE : S.IsWeightedRemaining μ W E) :
    ∃ H L d : M, S.IsRemaining W H ∧
      CodedRowSum S.bound H μ.width μ.row L d ∧
      seqAt L d S.bound = cardMask μ.copyBound E := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨H, hH⟩ := S.remaining_exists hI W
  let ν := S.remainingWeight μ hH hE
  obtain ⟨L, d, hd, he⟩ := ν.exists_sum_trace hI0
  exact ⟨H, L, d, hH, hd, he⟩

def RowConcentrated (S : WitnessSystem n M) : Prop :=
  ∀ K c : M, c < exp2 (K * S.bound) →
    ∀ L d : M, CodedRowSum S.bound S.code K c L d → 0 < seqAt L d S.bound →
      ∀ k : ℕ, 0 < k → ∃ W H J e : M, S.IsRemaining W H ∧
        CodedRowSum S.bound H K c J e ∧
        (k : M) * seqAt J e S.bound < seqAt L d S.bound

theorem Concentrated.rowConcentrated {S : WitnessSystem n M}
    (hconc : S.Concentrated) (hI : ModelsFirstOrderISigma n M) : S.RowConcentrated := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  intro K c hc L d hd hpos k hk
  let μ := CodedWeight.ofRow hI0 S.bound S.code K c hc
  have htrace : μ.IsSumTrace L d := hd
  have hnorm := μ.sum_trace_endpoint hI0 htrace
  have hμpos : 0 < μ.norm := hnorm ▸ hpos
  obtain ⟨W, E, hE, hsmall⟩ := hconc μ hμpos k hk
  obtain ⟨H, J, e, hH, hsum, hend⟩ := S.exists_remaining_sum_trace hI μ hE
  refine ⟨W, H, J, e, hH, hsum, ?_⟩
  rw [hend, hnorm]
  exact hsmall

theorem RowConcentrated.concentrated {S : WitnessSystem n M}
    (hrow : S.RowConcentrated) (hI0 : ModelsISigma 0 M ∅) : S.Concentrated := by
  intro μ hpos k hk
  obtain ⟨L, d, hd, hnorm⟩ := μ.exists_sum_trace hI0
  have hpos' : 0 < seqAt L d S.bound := hnorm.symm ▸ hpos
  obtain ⟨W, H, J, e, hH, hsum, hsmall⟩ :=
    hrow μ.width μ.row μ.row_lt L d hd hpos' k hk
  obtain ⟨E, hE⟩ := S.weightedRemaining_of_remaining hI0 μ hH
  let ν := S.remainingWeight μ hH hE
  have hνtrace : ν.IsSumTrace J e := hsum
  have hend := ν.sum_trace_endpoint hI0 hνtrace
  change seqAt J e S.bound = cardMask μ.copyBound E at hend
  refine ⟨W, E, hE, ?_⟩
  rwa [hend, hnorm] at hsmall

theorem concentrated_iff_rowConcentrated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) : S.Concentrated ↔ S.RowConcentrated :=
  ⟨fun h ↦ h.rowConcentrated hI,
    fun h ↦ h.concentrated ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)⟩

end WitnessSystem

def AllTotalRowConcentrated (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ S : WitnessSystem n M, S.Total → S.RowConcentrated

theorem allTotalConcentrated_iff_allTotalRowConcentrated
    (hI : ModelsFirstOrderISigma n M) :
    AllTotalConcentrated n M ↔ AllTotalRowConcentrated n M := by
  constructor
  · intro h S hS
    exact (S.concentrated_iff_rowConcentrated hI).mp (h S hS)
  · intro h S hS
    exact (S.concentrated_iff_rowConcentrated hI).mpr (h S hS)

end Pigeonhole_Principle
