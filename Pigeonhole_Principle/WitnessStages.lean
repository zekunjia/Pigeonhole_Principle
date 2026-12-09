module

public import Pigeonhole_Principle.WitnessSystemCoding
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem pi_hasWitnessBelow (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (W : M) :
    PiDefinable n (fun w : Fin 1 → M ↦ ∃ z < W, S.Rel (w 0) z) := by
  exact (S.pi_relation.bounded_ex hI (.const W)).congr (fun _ ↦ Iff.rfl)

theorem stage_exists (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (W : M) : ∃ D : M, S.IsStage W D := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hp : PiDefinable n (fun w : Fin 1 → M ↦
      bitM S.code (w 0) = 1 ∧ ∃ z < W, S.Rel (w 0) z) :=
    ((S.pi_hasWitnessBelow hI W).and_delta0
      ((Delta0Function.bit hI0 (.const S.code) (.var 0)).eq (.const 1))).congr
      (fun _ ↦ and_comm)
  obtain ⟨D, hD, hbits⟩ := hp.exists_bitmask hI S.bound
  exact ⟨D, hD, fun x hx ↦ hbits x hx⟩

theorem remaining_exists (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (W : M) : ∃ E : M, S.IsRemaining W E := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hp : SigmaDefinable n (fun w : Fin 1 → M ↦
      bitM S.code (w 0) = 1 ∧ ¬ ∃ z < W, S.Rel (w 0) z) :=
    ((S.pi_hasWitnessBelow hI W).not.and_delta0
      ((Delta0Function.bit hI0 (.const S.code) (.var 0)).eq (.const 1))).congr
      (fun _ ↦ and_comm)
  obtain ⟨E, hE, hbits⟩ := hp.exists_bitmask hI S.bound
  exact ⟨E, hE, fun x hx ↦ hbits x hx⟩

end WitnessSystem

end Pigeonhole_Principle
