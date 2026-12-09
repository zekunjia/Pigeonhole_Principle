module

public import Pigeonhole_Principle.OrdinaryArithmeticElimination
public import Pigeonhole_Principle.ArithDefinability

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder

attribute [local instance] reduct

variable {M : Type*} [ExpArith M] {b : Bool} {s q : ℕ}
    {P : (Fin q → M) → Prop}

theorem arithDefinable_of_block (hP : BlockDefinable b s P) : ArithDefinable b s P := by
  obtain ⟨p, φ, hφ, a, heφ⟩ := hP.exists_finite_parameters
  let ρ : Fin p → L2Term (p + q) := fun i ↦ .var (Fin.castAdd q i)
  let σ : Fin q → L2Term (p + q) := fun i ↦ .var (Fin.natAdd p i)
  obtain ⟨ψ, hψ, heψ⟩ := exists_block_translation hφ ρ σ
  refine ⟨p, a, ψ, hψ, ?_⟩
  intro v
  have h : FOHolds ψ (Fin.append a v) ↔ φ.Eval v a := by
    simpa only [ρ, σ, L2Term.eval_var, Fin.append_left, Fin.append_right] using
      heψ M (Fin.append a v)
  exact h.trans (heφ v).symm

theorem block_of_arithDefinable (hI1 : ModelsFirstOrderISigma 1 M)
    (hs : 1 ≤ s) (hP : ArithDefinable b s P) : BlockDefinable b s P := by
  obtain ⟨p, a, φ, hφ, heφ⟩ := hP
  have hf : BlockDefinable b s (fun v : Fin (p + q) → M ↦ FOHolds φ v) := by
    cases b with
    | false => exact pi_block_definable_original hI1 hs hφ
    | true => exact sigma_block_definable_original hI1 hs hφ
  exact (hf.specialize_prefix a).of_iff (fun v ↦ (heφ v).symm)

theorem arithDefinable_iff_block (hI1 : ModelsFirstOrderISigma 1 M) (hs : 1 ≤ s) :
    ArithDefinable b s P ↔ BlockDefinable b s P :=
  ⟨block_of_arithDefinable hI1 hs, arithDefinable_of_block⟩

theorem sigmaDefinable_iff_ordinary (hI1 : ModelsFirstOrderISigma 1 M) (hs : 1 ≤ s) :
    SigmaDefinable s P ↔ BlockDefinable true s P := arithDefinable_iff_block hI1 hs

theorem piDefinable_iff_ordinary (hI1 : ModelsFirstOrderISigma 1 M) (hs : 1 ≤ s) :
    PiDefinable s P ↔ BlockDefinable false s P := arithDefinable_iff_block hI1 hs

end Pigeonhole_Principle.OrdinaryArithmetic
