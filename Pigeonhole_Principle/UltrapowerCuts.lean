module

public import Pigeonhole_Principle.Quantile
public import Pigeonhole_Principle.CodedUltrapowerRows

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_cut_exception_mask (hI0 : ModelsISigma 0 M ∅)
    (D : M) (hD : 0 < D) (K c : M) {I : Set M} (hI : IsCut I)
    (k : ℕ) (hk : 0 < k) :
    ∃ E < exp2 D, (k : M) * cardMask D E < D ∧
      ∃ a : M, a ∈ I ∧ ∃ b : M, b ∉ I ∧
        ∀ i < D, bitM E i ≠ 1 → seqAt K c i ≤ a ∨ b ≤ seqAt K c i := by
  obtain ⟨A, _, hcard, hfull⟩ := exists_full_mask hI0 D
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (v 0)) :=
    Delta0Function.seq hI0 (.const K) (.const c) (.var 0)
  obtain ⟨d, hd, hds⟩ := hf.exists_seq_code hI0 K D (fun i _ ↦ seqAt_lt hI0 K c i)
  obtain ⟨a, ha, b, hb, E, hE, hEs, hsmall⟩ :=
    coded_cardinality_quantile hI0 D A K d hd hI k (Nat.one_le_iff_ne_zero.mpr hk.ne')
      (hcard.symm ▸ hD)
  refine ⟨E, hE, by rwa [hcard] at hsmall, a, ha, b, hb, ?_⟩
  intro i hi hnot
  have he : bitM E i = 1 ↔ a < seqAt K c i ∧ seqAt K c i < b := by
    rw [hEs i hi, hfull i hi]
    simp only [true_and, hds i hi, Matrix.cons_val_zero]
  by_cases hlow : seqAt K c i ≤ a
  · exact Or.inl hlow
  · exact Or.inr (le_of_not_gt (fun hhigh ↦ hnot (he.mpr ⟨lt_of_not_ge hlow, hhigh⟩)))

namespace CodedUltrapower

theorem leavesCutUnfilled_of_requirements (D : M)
    (U : Ultrafilter {i : M // i < D}) (hI0 : ModelsISigma 0 M ∅) (I : Set M)
    (hreq : ∀ K c : M, ∃ a : M, a ∈ I ∧ ∃ b : M, b ∉ I ∧
      {i | seqAt K c i.val ≤ a ∨ b ≤ seqAt K c i.val} ∈ U) :
    LeavesCutUnfilled (embed D U hI0) I := by
  intro x
  obtain ⟨⟨K, c⟩, rfl⟩ := ofRow_surjective D U hI0 x
  obtain ⟨a, ha, b, hb, hevent⟩ := hreq K c
  rcases (Ultrafilter.eventually_or (f := U)).mp hevent with hlo | hhi
  · refine Or.inl ⟨a, ha, ?_⟩
    change ArithGerm.ofFunction U (fun i ↦ seqAt K c i.val) ≤
      ArithGerm.ofFunction U (fun _ ↦ a)
    exact (ArithGerm.ofFunction_le_iff U).mpr hlo
  · refine Or.inr ⟨b, hb, ?_⟩
    change ArithGerm.ofFunction U (fun _ ↦ b) ≤
      ArithGerm.ofFunction U (fun i ↦ seqAt K c i.val)
    exact (ArithGerm.ofFunction_le_iff U).mpr hhi

end CodedUltrapower

end Pigeonhole_Principle
