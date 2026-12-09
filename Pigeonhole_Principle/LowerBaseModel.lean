module

public import Pigeonhole_Principle.GroundModelResults
public import Pigeonhole_Principle.SourcePartitionWidth
public import Pigeonhole_Principle.SourceConcentration
public import Pigeonhole_Principle.PartitionWidthTransfer
public import Pigeonhole_Principle.PreservationTheoremResults
public import Pigeonhole_Principle.PairCounterexamples
public import Pigeonhole_Principle.LowerBaseArithmetic

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

theorem exists_lowerBaseModel_succ (n : ℕ) :
    ∃ (K : Type) (arith : ExpArith K),
      let _ : ExpArith K := arith
      Countable K ∧ ModelsFirstOrderISigma (n + 1) K ∧ ModelsWPHP (n + 2) K ∧
        ∃ d : K, (∀ k : ℕ, (k : K) < d) ∧
          ∃ θ : FOFormula 4, θ.IsSigma (n + 2) ∧
            PairCounterexample θ (lowerBaseLength d) := by
  obtain ⟨M, arith, hM⟩ := exists_countable_model_with_definable_bounded_injection (n + 1) (Nat.zero_lt_succ n)
  let _ : ExpArith M := arith
  obtain ⟨hCount, hI, d, hd, γ, hγ, hG⟩ := hM
  let _ : Countable M := hCount
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let systems : Set (WitnessSystem (n + 1) M) :=
    Set.range (fun s : M ↦ SourcePartition.system γ hγ hI0 s d)
  have hs : ∀ S ∈ systems, S.HalfConcentrated := by
    rintro S ⟨s, rfl⟩
    exact SourcePartition.halfConcentrated γ hγ hI hI0 s d hG
  obtain ⟨K, arithK, e, he, hKCount, hK, hW, hcof, hpres, _hcuts⟩ :=
    exists_common_extension_of_half_concentrated_systems hI systems ∅ Set.countable_empty (by simp) hs
  let _ : ExpArith K := arithK
  have hdK (k : ℕ) : (k : K) < e d := by
    have h := (he.lt_iff (k : M) d).mp (hd k)
    rwa [he.map_natCast k] at h
  let ρ : FOFormula 4 := SourcePartition.formula γ hγ
  have hρ : ρ.IsPi (n + 1) := SourcePartition.formula_isPi γ hγ
  let θ : FOFormula 4 := packedComparisonFormula ρ hρ
  refine ⟨K, arithK, hKCount, hK, hW, e d, hdK,
    θ, packedComparisonFormula_isSigma ρ hρ, ?_⟩
  intro b
  obtain ⟨s, hbs⟩ := hcof (max b 2)
  have htwo : (2 : K) ≤ e s := (le_max_right b 2).trans hbs
  have hs2 : (2 : M) ≤ s := by
    apply (he.le_iff 2 s).mpr
    simpa only [he.map_two] using htwo
  let P := SourcePartition.partition γ hγ hI0 s d hs2
  let Q := P.mapCofinal hI hK he hcof
  have hmem : P.system ∈ systems := ⟨s, rfl⟩
  have hconc : Q.system.Concentrated := (hpres P.system hmem).1
  have hwidth : Q.WidthAtMost (exp2 (e d)) := by
    have h := P.mapCofinal_width hI hK he hcof
      (SourcePartition.widthAtMost γ hγ hI hI0 s d hs2 hG)
    simpa only [he.map_exp2 d] using h
  have hdpos : (0 : K) < e d := by simpa only [Nat.cast_zero] using hdK 0
  have hbpos : 1 ≤ subM (exp2 (e d)) 1 := one_le_subM_exp2 hdpos
  have hwidth' : Q.WidthAtMost (subM (exp2 (e d)) 1 + 1) := by
    rw [subM_add_cancel (one_le_exp2M (e d))]
    exact hwidth
  have hv : (e ∘ (![s, d] : Fin 2 → M)) = ![e s, e d] := by
    ext j
    fin_cases j <;> rfl
  have hθ (x y i : K) :
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc ![mPair (e s) (e d)] x) y) i) ↔
        ComparisonFormula.RawColor Q.system.formula Q.system.values Q.size x y i := by
    change FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc ![mPair (e s) (e d)] x) y) i) ↔
      ComparisonFormula.RawColor ρ (e ∘ ![s, d]) (e s) x y i
    rw [hv]
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using
      packedComparisonFormula_iff ρ hρ K hK (e s) (e d) x y i
  have hbound : b ≤ Q.size := (le_max_left b 2).trans hbs
  refine ⟨mPair (e s) (e d), ?_⟩
  simpa only [lowerBaseLength_eq] using
    Q.counterexample_on_subinterval hK hconc hbpos hwidth' hθ hbound

/-- A countable model of IΣₙ satisfies weak pigeonhole for Σₙ₊₁ formulas. On every initial
segment, one fixed formula with a suitable parameter defines a transitive two-coloring of
pairs with no coded homogeneous set of a fixed size. -/
theorem exists_weakPigeonhole_without_pairRamsey (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (arith : ExpArith K),
      let _ : ExpArith K := arith
      Countable K ∧ ModelsFirstOrderISigma n K ∧ ModelsWPHP (n + 1) K ∧
        ¬ ModelsFRTTwoPairs (n + 1) K ∧
        ∃ d : K, (∀ k : ℕ, (k : K) < d) ∧
          ∃ θ : FOFormula 4, θ.IsSigma (n + 1) ∧
            PairCounterexample θ (lowerBaseLength d) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    obtain ⟨K, arith, hK⟩ := exists_lowerBaseModel_succ n
    let _ : ExpArith K := arith
    obtain ⟨hc, hI, hW, d, hd, θ, hθ, hcounter⟩ := hK
    exact ⟨K, arith, hc, hI, hW, hcounter.not_modelsFRTTwoPairs hθ,
      d, hd, θ, hθ, hcounter⟩

end Pigeonhole_Principle
