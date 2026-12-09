module

public import Pigeonhole_Principle.GroundTripleFiredRequest
public import Pigeonhole_Principle.ArrayWitnessCollection

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith GroundInjection

universe u

variable {M : Type u} [ExpArith M]

theorem ground_request_witnesses {n : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M) (hI1 : ModelsFirstOrderISigma 1 M)
    (C : FOFormula 3) (hC : C.IsPi n) (κ : FOFormula 4) (hκ : κ.IsPi n)
    (hintro : ∀ p T Q τ i : M,
      RequestTable C (parameterA p) (parameterE0 p) T Q → TripleBelow (parameterE p) τ →
        HasColor (runColor p T Q) τ i → ∃ z, FOHolds κ ![z, τ, i, p])
    (h : ℕ) (p L l A d₁ d₂ d₃ v e t : M)
    (he₀ : ∀ m : ℕ, (m : M) < parameterE0 p)
    (hRamsey : ramseyBound 3 (parameterE0 p + 1) (3 * parameterE0 p) ≤ parameterC p)
    (hwidth : RobustWidths hI1 (4 * parameterE0 p) (h : M) L l)
    (hd₁ : ∀ j < (h : M), rowAt d₁ j = towerM hI1 (3 * parameterE0 p) (rowAt l j))
    (hd₂ : ∀ j < (h : M), rowAt d₂ j = towerM hI1 (2 * parameterE0 p) (rowAt l j))
    (hd₃ : ∀ j < (h : M), rowAt d₃ j = towerM hI1 (parameterE0 p) (rowAt l j))
    (hv : EncodesRequest v (h : M) L A d₁ d₂ d₃)
    (he : e < parameterE0 p)
    (hcandidate : Candidate C (parameterA p) e t)
    (hleast : ∀ s < t, ¬ Candidate C (parameterA p) e s)
    (htv : mUnpair1 t = v) :
    ∃ W Z, Selection (h : M) L W l ∧
      ArrayWitnessList (queryWitnessFormula.{u} κ hκ) p (h : M) L W A Z := by
  have hIn : ModelsFirstOrderISigma n M := hI.mono (Nat.le_succ n)
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨Q, _hQbound, hQ⟩ := exists_requestTable hIn hC (parameterA p) (parameterE0 p) t
  have htrigger : RequestTrigger Q e t :=
    (requestTrigger_iff_least hQ he le_rfl).mpr ⟨hcandidate, hleast⟩
  obtain ⟨W, hW, hans⟩ := fired_request_answers hI1 h p t Q L l A d₁ d₂ d₃ v e t
    he₀ hRamsey hwidth hd₁ hd₂ hd₃ hv he le_rfl htrigger htv
  have hpoint : ∀ π, SelectedPairProduct (h : M) L W π →
      ∃ z, FOHolds (queryWitnessFormula.{u} κ hκ) ![z, rowAt A π, p] := by
    intro π hπ
    obtain ⟨z, hz⟩ := exists_queryWitness_of_run_answer hI0 κ hintro hQ (hans π hπ)
    exact ⟨z, (queryWitnessFormula_iff hIn κ hκ z (rowAt A π) p).mpr hz⟩
  obtain ⟨Z, hZ⟩ := exists_arrayWitnessList_of_pointwise hI
    (queryWitnessFormula.{u} κ hκ) (queryWitnessFormula_isPi κ hκ) p (h : M) L W A hpoint
  exact ⟨W, Z, hW, hZ⟩

end Pigeonhole_Principle.GroundTriples
