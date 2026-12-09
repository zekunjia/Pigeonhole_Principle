module

public import Pigeonhole_Principle.RelativeRandomnessExpansion

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith
universe u
variable {M : Type u} [ExpArith M]

def OracleConcentration (Z : Set M) : Prop :=
  ∀ {P : (Fin 2 → M) → Prop}, OracleSigmaDefinable 2 Z P → ∀ B : M, 0 < B →
    (∀ i < B, ∃ t, P ![i,t]) → ∀ k : ℕ,
      ∃ W E : M, (k:M)*cardMask B E < B ∧ ∀ i < B, bitM E i = 0 → ∃ t < W, P ![i,t]

theorem empty_concentration (hI : ModelsFirstOrderISigma 1 M) (hw : ModelsWPHP 2 M) :
    OracleConcentration (∅ : Set M) := by
  rintro P ⟨p,a,φ,hφ,he⟩
  apply concentrate_witnesses hI hw
  refine ⟨p,a,φ.eraseSets,hφ.eraseSets,fun v ↦ ?_⟩
  rw [L2Formula.holds_eraseSets]
  have sets : (fun _ : Fin 1 => (∅ : Set M)) = ![∅] := by ext i; fin_cases i; rfl
  rw [sets]
  exact he v

end Pigeonhole_Principle.HalfMeasureTrees
