module

public import Pigeonhole_Principle.GroundSkolemTruth
public import Pigeonhole_Principle.StaticConstraints

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground.Fragment

open ExpArith GroundMatrix
universe u
variable {M : Type u} [ExpArith M] {hPA : ModelsFirstOrderPA M} {K : ℕ} {decode : ℕ → Schema}
variable (D : Fragment hPA K decode)

theorem static_facts : Static.Facts D.assignment :=
  Static.facts_of_interpretation D.assignment D.val D.interpret
    (fun s t ↦ (D.atom_mem 0 s t).trans (by simp [relation]))
    (fun s t ↦ (D.atom_mem 1 s t).trans (by simp [relation]))
    D.evaluation.numeral D.evaluation.application D.add D.mul (fun s ↦ D.exp s 0)

theorem assignment_prefix_mask (b : M) :
    ∃ A < exp2 b, Agree D.assignment (BinaryString.mk b A) b := by
  obtain ⟨A,_,agree⟩ := D.assignment_mask b
  have hrev : Delta0Definable (fun v : Fin 1 → M ↦ bitM A (BinaryString.reverseIndex b (v 0)) = 1) :=
    (Delta0Function.bit hPA.isSigma0 (.const A)
      ((Delta0Function.const b).subM ((Delta0Function.var 0).add (.const 1)))).eq (.const 1)
  obtain ⟨B,hB,hbits⟩ := CodedSkolemCover.mask_of_definable (.of_delta0 hrev) hPA b
  refine ⟨B,hB,fun q hq ↦ ?_⟩
  change bitM (BinaryString.value (BinaryString.mk b B))
    (BinaryString.reverseIndex (BinaryString.length (BinaryString.mk b B)) q) = 1 ↔ _
  rw [BinaryString.value_mk hPA.isSigma0,BinaryString.length_mk hPA.isSigma0]
  have h := hbits _ (BinaryString.reverseIndex_lt hq)
  change bitM B (BinaryString.reverseIndex b q) = 1 ↔
    bitM A (BinaryString.reverseIndex b (BinaryString.reverseIndex b q)) = 1 at h
  rw [BinaryString.reverseIndex_invol hq] at h
  exact h.trans (agree q hq)

theorem static_check {b A : M} (agree : Agree D.assignment (BinaryString.mk b A) b) :
    Static.check.eval ![b,A] := Static.check_of_agreement b A D.assignment D.static_facts agree

end Pigeonhole_Principle.UniversalSequence.Ground.Fragment
