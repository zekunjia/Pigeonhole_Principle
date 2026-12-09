module

public import Pigeonhole_Principle.InternalSumsWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem InternalSumFamily.exists_coded_traces (hI0 : ModelsISigma 0 M ∅)
    {B : M} {f : (Fin 2 → M) → M} (R : InternalSumFamily B f) (D : M) :
    ∃ J Kout cout : M, cout < exp2 (Kout * D) ∧
      ∀ i < D, seqAt Kout cout i < exp2 (J * (B + 1)) ∧
        IsInternalSum B (fun x ↦ f ![i, x]) (seqAt J (seqAt Kout cout i)) ∧
        ∀ x ≤ B, seqAt J (seqAt Kout cout i) x = R.sum ![i, x] := by
  let J := R.bound + 1
  obtain ⟨d, hd, hdb, hds⟩ := R.definable.exists_tabulation hI0 J (B + 1)
    (fun v x _ ↦ lt_of_le_of_lt (R.le_bound (Fin.snoc v x))
      (lt_trans (ExpArith.lt_add_one _) (ExpArith.lt_exp2 _)))
  obtain ⟨cout, hcout, hcs⟩ := hd.exists_seq_code hI0 (J * (B + 1)) D
    (fun i _ ↦ hdb ![i])
  have hseq (i x : M) (hx : x ≤ B) : seqAt J (d ![i]) x = R.sum ![i, x] := by
    have hv : Fin.snoc ![i] x = ![i, x] := by
      ext j
      fin_cases j <;> rfl
    simpa only [hv] using hds ![i] x (lt_add_one_iff.mpr hx)
  refine ⟨J, J * (B + 1), cout, hcout, fun i hi ↦ ?_⟩
  rw [hcs i hi]
  refine ⟨hdb ![i], ⟨?_, ?_⟩, hseq i⟩
  · exact (hseq i 0 zero_le).trans (R.spec_binary i).1
  · intro x hx
    rw [hseq i (x + 1) (add_one_le_iff.mpr hx), hseq i x hx.le]
    exact (R.spec_binary i).2 x hx

end Pigeonhole_Principle
