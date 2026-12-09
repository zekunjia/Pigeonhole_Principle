module

public import Pigeonhole_Principle.UniversalArithmeticFormulas
public import Pigeonhole_Principle.NaturalFormulaDefinability
public import Pigeonhole_Principle.DefinableHullDefinitions
public import Pigeonhole_Principle.GroundInjectionFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith GroundInjection

theorem UniversalPiFormula.exists_skolemPresentation_nat {n : ℕ}
    (U : UniversalPiFormula n) : Nonempty (SkolemPresentation n ℕ) := by
  have hI0 : ModelsISigma 0 ℕ ∅ := modelsISigma_nat 0 ∅
  have hCand : PiDefinable n (fun v : Fin 3 → ℕ ↦
      FOHolds U.formula ![v 1, mPair (v 2) (v 0)]) := by
    exact ((PiDefinable.of_formula U.formula U.isPi).comp
      ![fun v : Fin 3 → ℕ ↦ v 1, fun v ↦ mPair (v 2) (v 0)] (by
        intro i; fin_cases i
        · exact .var 1
        · exact .pair hI0 (.var 2) (.var 0))).congr (fun v ↦
        U.formula.holds_congr (by intro i; fin_cases i <;> rfl) (fun _ ↦ rfl))
  obtain ⟨C, hC, hCiff⟩ := ArithDefinable.exists_nat_formula hCand
  obtain ⟨G, hG, hGiff⟩ := exists_leastCodeGraphFormula.{0} C hC
  refine ⟨⟨G, hG, ?_, ?_⟩⟩
  · intro a e x y hx hy
    exact leastCodeGraph_unique
      ((hGiff ℕ (modelsFirstOrderISigma_nat n) a e x).mp hx)
      ((hGiff ℕ (modelsFirstOrderISigma_nat n) a e y).mp hy)
  · intro χ hχ
    have hPacked : PiDefinable n (fun v : Fin 1 → ℕ ↦
        FOHolds χ ![mUnpair2 (v 0), mUnpair1 (mUnpair1 (v 0)),
          mUnpair2 (mUnpair1 (v 0))]) := by
      exact ((PiDefinable.of_formula χ hχ).comp
        ![fun v : Fin 1 → ℕ ↦ mUnpair2 (v 0),
          fun v ↦ mUnpair1 (mUnpair1 (v 0)),
          fun v ↦ mUnpair2 (mUnpair1 (v 0))] (by
            intro i; fin_cases i
            · exact .unpairRight hI0 (.var 0)
            · exact .unpairLeft hI0 (.unpairLeft hI0 (.var 0))
            · exact .unpairRight hI0 (.unpairLeft hI0 (.var 0)))).congr
        (fun v ↦ χ.holds_congr (by intro i; fin_cases i <;> rfl) (fun _ ↦ rfl))
    obtain ⟨β, hβ, hβiff⟩ := ArithDefinable.exists_nat_formula hPacked
    obtain ⟨e, he⟩ := U.universal β hβ
    have hdecode (a q : ℕ) :
        Candidate C a e q ↔ FOHolds χ ![a, mUnpair1 q, mUnpair2 q] := by
      have hc := hCiff ![a, e, q]
      change Candidate C a e q ↔ FOHolds U.formula ![e, mPair q a] at hc
      rw [hc, he, hβiff]
      simp only [Matrix.cons_val_zero, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    refine ⟨e, fun a ha ↦ ?_⟩
    have hex : ∃ q : ℕ, Candidate C a e q := by
      obtain ⟨y, z, hyz⟩ := ha
      refine ⟨mPair y z, (hdecode a _).mpr ?_⟩
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hyz
    obtain ⟨q, hq⟩ := exists_leastRelWitness (modelsFirstOrderISigma_nat n)
      (pi_candidate hC a) e hex
    exact ⟨mUnpair1 q,
      (hGiff ℕ (modelsFirstOrderISigma_nat n) a e (mUnpair1 q)).mpr ⟨q, hq, rfl⟩,
      mUnpair2 q, (hdecode a q).mp hq.1⟩

noncomputable def UniversalPiFormula.skolemPresentationNat {n : ℕ}
    (U : UniversalPiFormula n) : SkolemPresentation n ℕ :=
  Classical.choice U.exists_skolemPresentation_nat

end Pigeonhole_Principle
