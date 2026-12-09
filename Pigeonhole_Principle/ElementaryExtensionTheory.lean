module

public import Pigeonhole_Principle.ElementaryExtensionLos

@[expose] public section

namespace Pigeonhole_Principle

universe u

def successorSubstitution (m : ℕ) : Fin (m + 1) → L2Term (m + 1) :=
  Fin.snoc (fun j ↦ .var j.castSucc) (.add (.var (Fin.last m)) .one)

def inductionInstance {m : ℕ} (φ : FOFormula (m + 1)) : FOFormula m :=
  .imp (φ.substLast .zero)
    (.imp (.all (.imp φ (φ.substVars (successorSubstitution m)))) φ.all)

theorem holds_inductionInstance_iff {M : Type u} [ExpArith M]
    {m : ℕ} (φ : FOFormula (m + 1)) (v : Fin m → M) :
    FOHolds (inductionInstance φ) v ↔
      (FOHolds φ (Fin.snoc v 0) →
        (∀ x : M, FOHolds φ (Fin.snoc v x) → FOHolds φ (Fin.snoc v (x + 1))) →
          ∀ x : M, FOHolds φ (Fin.snoc v x)) := by
  have hvec (x : M) : (fun j ↦ (successorSubstitution m j).eval (Fin.snoc v x)) =
      Fin.snoc v (x + 1) := by
    ext j
    cases j using Fin.lastCases <;> simp [successorSubstitution]
  simp only [FOHolds, inductionInstance, L2Formula.holds_imp, L2Formula.holds_all,
    L2Formula.holds_substLast, L2Formula.holds_substVars, L2Term.eval_zero, hvec]

namespace ElementaryExtension

variable {M : Type u} [ExpArith M] (U : Ultrafilter M)

theorem modelsFirstOrderISigma {n : ℕ} (hM : ModelsFirstOrderISigma n M) :
    ModelsFirstOrderISigma n (Carrier U) := by
  intro m φ hφ v h0 hs x
  have hsource (w : Fin m → M) : FOHolds (inductionInstance φ) w :=
    (holds_inductionInstance_iff φ w).mpr (fun hzero hsucc ↦ hM φ hφ w hzero hsucc)
  have htarget := all_valuations_transfer U (inductionInstance φ) hsource v
  exact (holds_inductionInstance_iff φ v).mp htarget h0 hs x

end ElementaryExtension

end Pigeonhole_Principle
