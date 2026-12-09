module

public import Pigeonhole_Principle.GroundTripleWitnessFormula
public import Pigeonhole_Principle.FixedColorRamseyScheme

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

noncomputable def colorMatrix {n : ℕ} (κ : FOFormula 4) (hκ : κ.IsPi n) :
    UniformPiPredicate.{u} n 6 :=
  (UniformPiPredicate.of_formula κ hκ).comp
    ![.var 5, .tripleCode (.var 1) (.var 2) (.var 3), .var 4, .var 0]

noncomputable def colorFormula {n : ℕ} (κ : FOFormula 4) (hκ : κ.IsPi n) : FOFormula 5 :=
  (colorMatrix.{u} κ hκ).formula.ex

theorem colorFormula_isSigma {n : ℕ} (κ : FOFormula 4) (hκ : κ.IsPi n) :
    (colorFormula.{u} κ hκ).IsSigma (n + 1) :=
  (L2Formula.IsSigma.of_isPi (colorMatrix κ hκ).isPi).ex

variable {M : Type u} [ExpArith M]

theorem colorFormula_iff {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    (κ : FOFormula 4) (hκ : κ.IsPi n) (p a b c i : M) :
    FOHolds (colorFormula.{u} κ hκ) ![p, a, b, c, i] ↔
      ∃ z, FOHolds κ ![z, tripleCode a b c, i, p] := by
  simp only [colorFormula, FOHolds, L2Formula.holds_ex]
  refine exists_congr fun z ↦ ?_
  have h := (colorMatrix.{u} κ hκ).holds_iff hI (Fin.snoc ![p, a, b, c, i] z)
  change FOHolds (colorMatrix.{u} κ hκ).formula _ ↔ _
  rw [h]
  change FOHolds κ _ ↔ FOHolds κ _
  apply iff_of_eq
  congr 1
  ext j
  fin_cases j <;> rfl

theorem colorFormula_tuple_iff {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    (κ : FOFormula 4) (hκ : κ.IsPi n) (p : M) (x : Fin 3 → M) (i : M) :
    FOHolds (colorFormula.{u} κ hκ) (Fin.snoc (Fin.append ![p] x) i) ↔
      ∃ z, FOHolds κ ![z, tripleCode (x 0) (x 1) (x 2), i, p] := by
  have henv : Fin.snoc (Fin.append ![p] x) i = ![p, x 0, x 1, x 2, i] := by
    ext j
    fin_cases j <;> rfl
  rw [henv]
  exact colorFormula_iff hI κ hκ p _ _ _ i

def ColorFunctional (κ : FOFormula 4) (p : M) : Prop :=
  ∀ τ : M, TripleBelow (parameterE p) τ → ∀ i < 2, ∀ j < 2, ∀ z w : M,
    FOHolds κ ![z, τ, i, p] → FOHolds κ ![w, τ, j, p] → i = j

theorem total_queries_coloring {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    (κ : FOFormula 4) (hκ : κ.IsPi n) (p b : M) (hb : b ≤ parameterE p)
    (htotal : ∀ s, ∃ w, QueryWitness κ w s p) (hfun : ColorFunctional κ p) :
    FormulaColoring (r := 3) (colorFormula.{u} κ hκ) ![p] b 2 := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  intro x hx hxb
  have hτ : TripleBelow (parameterE p) (tripleCode (x 0) (x 1) (x 2)) := by
    simpa only [TripleBelow, tripleFirst_code hI0, tripleSecond_code hI0,
      tripleThird_code hI0] using And.intro (hx (by decide : (0 : Fin 3) < 1))
        (And.intro (hx (by decide : (1 : Fin 3) < 2)) ((hxb 2).trans_le hb))
  obtain ⟨i, hi, z, hz⟩ := total_queries_give_triple_color hI0 κ p htotal hτ
  refine ⟨i, ⟨hi, (colorFormula_tuple_iff hI κ hκ p x i).mpr ⟨z, hz⟩⟩, ?_⟩
  intro j hj
  obtain ⟨w, hw⟩ := (colorFormula_tuple_iff hI κ hκ p x j).mp hj.2
  exact hfun _ hτ j hj.1 i hi w z hw hz

theorem total_queries_no_homogeneous {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    (κ : FOFormula 4) (hκ : κ.IsPi n) (p b : M) (hb : b ≤ parameterE p)
    (htotal : ∀ s, ∃ w, QueryWitness κ w s p) (hfun : ColorFunctional κ p) :
    ∀ c : M, ∀ i < 2,
      ¬ FormulaHomogeneousSequence (r := 3) (colorFormula.{u} κ hκ) ![p] (parameterC p) b c i := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  intro c i hi hhom
  let σ := mPair b c
  have hσ : IncreasingRow (parameterC p) (parameterE p) σ := by
    intro j hj
    simp only [σ, rowAt_pair hI0]
    exact ⟨(hhom.2.1 j hj).trans_le hb, fun t ht ↦ hhom.2.2.1 t j ht hj⟩
  obtain ⟨j₀, j₁, hj₀, hj₁, ⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩ :=
    total_queries_give_two_colors hI0 κ p htotal hσ
  have htarget (j : M) (hj : TripleBelow (parameterC p) j) :
      ∃ z, FOHolds κ ![z, rowTriple σ j, i, p] := by
    let q : Fin 3 → M := ![tripleFirst j, tripleSecond j, tripleThird j]
    have hq : StrictMono q := by
      intro r s hrs
      fin_cases r <;> fin_cases s <;> simp_all [q]
      · exact hj.1
      · exact hj.1.trans hj.2.1
      · exact hj.2.1
    have hqb : ∀ r, q r < parameterC p := by
      intro r
      fin_cases r
      · exact hj.1.trans (hj.2.1.trans hj.2.2)
      · exact hj.2.1.trans hj.2.2
      · exact hj.2.2
    have hh := (colorFormula_tuple_iff hI κ hκ p (fun r ↦ seqAt b c (q r)) i).mp
      (hhom.2.2.2 q hq hqb)
    simpa [rowTriple, σ, rowAt_pair hI0, q] using hh
  obtain ⟨w₀, hw₀⟩ := htarget j₀ hj₀
  obtain ⟨w₁, hw₁⟩ := htarget j₁ hj₁
  have h0 : i = 0 := hfun _ (hσ.rowTriple_below hI0 hj₀) i hi 0 (by norm_num)
    w₀ z₀ hw₀ hz₀
  have h1 : i = 1 := hfun _ (hσ.rowTriple_below hI0 hj₁) i hi 1 (by norm_num)
    w₁ z₁ hw₁ hz₁
  exact zero_ne_one (h0.symm.trans h1)

end Pigeonhole_Principle.GroundTriples
