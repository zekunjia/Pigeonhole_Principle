module

public import Pigeonhole_Principle.WitnessSystemCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem exists_stageWitnessRow (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) {W D : M} (hD : S.IsStage W D) :
    ∃ c < exp2 (W * S.bound), ∀ x < S.bound,
      bitM D x = 1 → seqAt W c x < W ∧ S.Rel x (seqAt W c x) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hR : PiDefinable n (fun v : Fin 2 → M ↦
      bitM D (v 0) = 1 → S.Rel (v 0) (v 1) ∧ v 1 < W) :=
    (S.pi_relation.and_delta0 ((Delta0Function.var 1).lt (.const W))).guard_delta0
      ((Delta0Function.bit hI0 (.const D) (.var 0)).eq (.const 1))
  obtain ⟨c, hc, hs⟩ := hR.exists_seq_code hI W S.bound (by
    intro x hx
    by_cases hbit : bitM D x = 1
    · obtain ⟨z, hz, hrel⟩ := ((hD.2 x hx).mp hbit).2
      exact ⟨z, lt_trans hz (lt_exp2 W), fun _ ↦ ⟨hrel, hz⟩⟩
    · exact ⟨0, exp2_pos W, fun h ↦ (hbit h).elim⟩)
  exact ⟨c, hc, fun x hx hbit ↦ (hs x hx hbit).symm⟩

end WitnessSystem

end Pigeonhole_Principle
