module

public import Pigeonhole_Principle.PairAvoidanceRequirements

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def PairWitness {p : ℕ} (ρ : FOFormula (p + 4)) (v : Fin p → M)
    (a b i z : M) : Prop := FOHolds ρ (Fin.append v ![a, b, i, z])

def ResolvedPairAt {p : ℕ} (ρ : FOFormula (p + 4)) (v : Fin p → M)
    (k B a b : M) : Prop := ∃ i < k, ∃ z < B, PairWitness ρ v a b i z

theorem pi_pairWitness {n p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n)
    (v : Fin p → M) :
    PiDefinable n (fun w : Fin 4 → M ↦ PairWitness ρ v (w 0) (w 1) (w 2) (w 3)) := by
  refine (PiDefinable.of_formula_params ρ hρ v).congr fun w ↦ ?_
  have hw : w = ![w 0, w 1, w 2, w 3] := by ext j; fin_cases j <;> rfl
  rw [hw]
  rfl

theorem pi_resolvedPairAt {n p : ℕ} (hI : ModelsFirstOrderISigma n M)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (v : Fin p → M) (k B : M) :
    PiDefinable n (fun w : Fin 2 → M ↦ ResolvedPairAt ρ v k B (w 0) (w 1)) := by
  exact (((pi_pairWitness ρ hρ v).bounded_ex hI (.const B)).bounded_ex hI (.const k)).congr
    (fun _ ↦ Iff.rfl)

end Pigeonhole_Principle
