module

public import Pigeonhole_Principle.UniversalExtension
public import Pigeonhole_Principle.UniversalFormulaNormalization
public import Pigeonhole_Principle.UniversalHCComplexity

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M K : Type u} [ExpArith M] [ExpArith K]

def FormulaHoldsInSomeWPHPExtension (n : ℕ) {p : ℕ}
    (α : FOFormula p) (v : Fin p → M) : Prop :=
  ∃ (N : Type u) (arith : ExpArith N),
    let _ : ExpArith N := arith
    ∃ (e : M → N) (_he : IsSigmaElementary (n + 2) e),
      ModelsFirstOrderISigma (n + 1) N ∧ ModelsWPHP (n + 2) N ∧ FOHolds α (e ∘ v)

def FormulaHoldsInEveryWPHPExtension (n : ℕ) {p : ℕ}
    (β : FOFormula p) (v : Fin p → M) : Prop :=
  ∀ (N : Type u) (arith : ExpArith N),
    let _ : ExpArith N := arith
    ∀ (e : M → N), IsSigmaElementary (n + 2) e →
      ModelsFirstOrderISigma (n + 1) N → ModelsWPHP (n + 2) N → FOHolds β (e ∘ v)

theorem pi_formula_possible_of_witness_universality {n : ℕ}
    (hK : ModelsFirstOrderISigma (n + 1) K) (hKW : ModelsWPHP (n + 2) K)
    (e : M → K) (he : IsSigmaElementary (n + 2) e)
    (hpossible : ∀ {p : ℕ} (ρ : FOFormula (p + 2)) (_hρ : ρ.IsPi (n + 1))
      (v : Fin p → M), FormulaEveryInputHasWitness ρ (e ∘ v) ↔
        HasEveryInputWPHPExtension n ρ v)
    {p : ℕ} (α : FOFormula p) (hα : α.IsPi (n + 3)) (v : Fin p → M) :
    FOHolds α (e ∘ v) ↔ FormulaHoldsInSomeWPHPExtension n α v := by
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_forall_exists_matrix.{u} α hα
  have hK0 : ModelsISigma 0 K ∅ := (modelsFirstOrderISigma_iff 0 K).mp hK.zero
  constructor
  · intro h
    exact ⟨K, inferInstance, e, he, hK, hKW, h⟩
  · rintro ⟨N, arith, f, hf, hN, hNW, hαN⟩
    let _ : ExpArith N := arith
    have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
    apply (hρiff K hK0 (e ∘ v)).mpr
    apply (hpossible ρ hρ v).mpr
    exact ⟨N, arith, f, hf, hN, hNW, (hρiff N hN0 (f ∘ v)).mp hαN⟩

theorem sigma_formula_necessary_of_pi_universality {n : ℕ}
    (hK : ModelsFirstOrderISigma (n + 1) K) (hKW : ModelsWPHP (n + 2) K)
    (e : M → K) (he : IsSigmaElementary (n + 2) e)
    (hpossible : ∀ {p : ℕ} (α : FOFormula p) (_hα : α.IsPi (n + 3))
      (v : Fin p → M), FOHolds α (e ∘ v) ↔ FormulaHoldsInSomeWPHPExtension n α v)
    {p : ℕ} (β : FOFormula p) (hβ : β.IsSigma (n + 3)) (v : Fin p → M) :
    FOHolds β (e ∘ v) ↔ FormulaHoldsInEveryWPHPExtension n β v := by
  obtain ⟨α, hα, hαiff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{u} hβ
  constructor
  · intro hβK N arith
    let _ : ExpArith N := arith
    dsimp only
    intro f hf hN hNW
    by_contra hβN
    have hαN : FOHolds α (f ∘ v) :=
      (hαiff N (f ∘ v) (emptySetAssignment N)).mpr hβN
    have hαK := (hpossible α hα v).mpr ⟨N, arith, f, hf, hN, hNW, hαN⟩
    exact (hαiff K (e ∘ v) (emptySetAssignment K)).mp hαK hβK
  · intro h
    exact h K inferInstance e he hK hKW

theorem exists_uniform_bound_for_unwitnessed_input {n p : ℕ}
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    (hnot : ¬ FOHolds (universalHCFormula.{u} ρ hρ) v) :
    ∃ b : M, 0 < b ∧
      ∀ (N : Type u) [ExpArith N] (_hN : ModelsFirstOrderISigma (n + 1) N)
        (e : M → N) (_he : IsSigmaElementary (n + 2) e) (_hW : ModelsWPHP (n + 2) N),
        ∃ x : N, x < e b ∧
          ∀ z : N, ¬ FOHolds ρ (Fin.snoc (Fin.snoc (e ∘ v) x) z) :=
  universal_missing_input_bound hM ρ hρ v
    (fun h ↦ hnot ((universalHCFormula_iff ρ hρ M hM v).mpr h))

/-- A countable model of IΣₙ has a cofinal Σₙ₊₁-elementary extension satisfying weak
pigeonhole and realizing exactly the ground-parameter Πₙ₊₂ sentences true in some
Σₙ₊₁-elementary extension satisfying weak pigeonhole. Any prescribed countable family of
cuts can be left unfilled. -/
theorem exists_pi_universal_weakPigeonhole_extension {n : ℕ} [Countable M]
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    ∃ (K : Type u) (arith : ExpArith K),
      let _ : ExpArith K := arith
      ∃ (e : M → K) (_he : IsSigmaElementary (n + 2) e),
        Countable K ∧ ModelsFirstOrderISigma (n + 1) K ∧ ModelsWPHP (n + 2) K ∧
        IsCofinalMap e ∧ (∀ I ∈ cuts, LeavesCutUnfilled e I) ∧
        (∀ {p : ℕ} (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M),
          (universalHCFormula.{u} ρ hρ).IsPi (n + 3) ∧
          (FormulaEveryInputHasWitness ρ (e ∘ v) ↔ HasEveryInputWPHPExtension n ρ v) ∧
          (FormulaEveryInputHasWitness ρ (e ∘ v) ↔
            FOHolds (universalHCFormula.{u} ρ hρ) v)) ∧
        (∀ {p : ℕ} (α : FOFormula p), α.IsPi (n + 3) → ∀ v : Fin p → M,
          FOHolds α (e ∘ v) ↔ FormulaHoldsInSomeWPHPExtension n α v) ∧
        (∀ {p : ℕ} (β : FOFormula p), β.IsSigma (n + 3) → ∀ v : Fin p → M,
          FOHolds β (e ∘ v) ↔ FormulaHoldsInEveryWPHPExtension n β v) ∧
        ∀ {p : ℕ} (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M),
          ¬ FOHolds (universalHCFormula.{u} ρ hρ) v →
          ∃ b : M, 0 < b ∧
            ∀ (N : Type u) [ExpArith N] (_hN : ModelsFirstOrderISigma (n + 1) N)
              (f : M → N) (_hf : IsSigmaElementary (n + 2) f) (_hW : ModelsWPHP (n + 2) N),
              ∃ x : N, x < f b ∧
                ∀ z : N, ¬ FOHolds ρ (Fin.snoc (Fin.snoc (f ∘ v) x) z) := by
  obtain ⟨K, arith, e, he, hKcount, hK, hKW, hcof, hCut, hcore⟩ :=
    universal_extension_core hM cuts hcount hcuts
  let _ : ExpArith K := arith
  have hpossible : ∀ {p : ℕ} (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
      (v : Fin p → M), FormulaEveryInputHasWitness ρ (e ∘ v) ↔
        HasEveryInputWPHPExtension n ρ v := fun ρ hρ v ↦ (hcore ρ hρ v).1
  have hpi : ∀ {p : ℕ} (α : FOFormula p), α.IsPi (n + 3) → ∀ v : Fin p → M,
      FOHolds α (e ∘ v) ↔ FormulaHoldsInSomeWPHPExtension n α v :=
    pi_formula_possible_of_witness_universality hK hKW e he hpossible
  refine ⟨K, arith, e, he, hKcount, hK, hKW, hcof, hCut, ?_, hpi,
    sigma_formula_necessary_of_pi_universality hK hKW e he hpi, ?_⟩
  · intro p ρ hρ v
    exact ⟨universalHCFormula_isPi ρ hρ, (hcore ρ hρ v).1,
      (hcore ρ hρ v).2.trans (universalHCFormula_iff ρ hρ M hM v).symm⟩
  · intro p ρ hρ v hnot
    exact exists_uniform_bound_for_unwitnessed_input hM ρ hρ v hnot

end Pigeonhole_Principle
