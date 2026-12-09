module

public import Pigeonhole_Principle.UniversalTheoremResults
public import Pigeonhole_Principle.ConcentrationResults

@[expose] public section

namespace Pigeonhole_Principle

universe u

/-- Concentration characterizes the witness systems that can stay total in a Σₙ₊₁-elementary
extension satisfying weak pigeonhole. One countable cofinal such extension preserves all
concentrated systems, leaves the prescribed cuts unfilled, and realizes exactly the
ground-parameter Πₙ₊₂ sentences true in some Σₙ₊₁-elementary extension satisfying weak
pigeonhole. Here n denotes the positive induction level. -/
theorem concentration_and_universal_weakPigeonhole_extension {n : ℕ} {M : Type u} [ExpArith M] [Countable M]
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    (ModelsWPHP (n + 2) M ↔ AllTotalConcentrated (n + 1) M) ∧
    (∀ S : WitnessSystem (n + 1) M, S.HasTotalWPHPExtension ↔ S.Concentrated) ∧
    ∃ (K : Type u) (arith : ExpArith K),
      let _ : ExpArith K := arith
      ∃ (e : M → K) (he : IsSigmaElementary (n + 2) e),
        Countable K ∧ ModelsFirstOrderISigma (n + 1) K ∧ ModelsWPHP (n + 2) K ∧
        IsCofinalMap e ∧ (∀ I ∈ cuts, LeavesCutUnfilled e I) ∧
        (∀ S : WitnessSystem (n + 1) M, S.Concentrated → (S.map he).Concentrated) ∧
        ∀ {p : ℕ} (α : FOFormula p), α.IsPi (n + 3) → ∀ v : Fin p → M,
          FOHolds α (e ∘ v) ↔ FormulaHoldsInSomeWPHPExtension n α v := by
  let systems : Set (WitnessSystem (n + 1) M) := {S | S.HalfConcentrated}
  obtain ⟨K, arith, e, he, hKcount, hK, hW, hcof, hsystems, hCut⟩ :=
    exists_common_extension_of_half_concentrated_systems hM systems cuts hcount hcuts (fun _ hS ↦ hS)
  let _ : ExpArith K := arith
  have hpres : ∀ S : WitnessSystem (n + 1) M,
      S.Concentrated → (S.map he).Concentrated :=
    fun S hS ↦ (hsystems S hS.halfConcentrated).1
  refine ⟨wphp_iff_allTotalConcentrated hM, ?_,
    ⟨K, arith, e, he, hKcount, hK, hW, hcof, hCut, hpres, ?_⟩⟩
  · intro S
    constructor
    · intro h
      exact (h.concentrated hM).2.1
    · intro h
      exact ⟨K, arith, e, he, hK, hW, (hsystems S h.halfConcentrated).2⟩
  · have hpossible : ∀ {p : ℕ} (ρ : FOFormula (p + 2)) (_hρ : ρ.IsPi (n + 1))
          (v : Fin p → M), FormulaEveryInputHasWitness ρ (e ∘ v) ↔
            HasEveryInputWPHPExtension n ρ v := by
      intro p ρ hρ v
      constructor
      · intro ht
        exact ⟨K, arith, e, he, hK, hW, ht⟩
      · intro ht
        exact formulaEveryInput_of_HC hM hK he hcof hpres ρ hρ v
          (HC_of_hasEveryInputWPHPExtension hM ρ hρ v ht)
    intro p α hα v
    exact pi_formula_possible_of_witness_universality hK hW e he hpossible α hα v

end Pigeonhole_Principle
