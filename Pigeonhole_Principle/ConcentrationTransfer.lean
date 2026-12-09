module

public import Pigeonhole_Principle.ConcentrationComplexityResults
public import Pigeonhole_Principle.WitnessSystemExtensions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

namespace IsSigmaElementary

variable {l : ℕ} {e : M → N}

theorem rowCodeBound_iff (he : IsSigmaElementary l e) (B K c : M) :
    c < exp2 (K * B) ↔ e c < exp2 (e K * e B) := by
  simpa only [he.map_exp2, he.map_mul] using he.lt_iff c (exp2 (K * B))

theorem codedRowSum_iff (he : IsSigmaElementary l e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (B A K c L d : M) :
    CodedRowSum B A K c L d ↔ CodedRowSum (e B) (e A) (e K) (e c) (e L) (e d) := by
  let φ : FOFormula 6 := codedRowSumFormula (.var 0) (.var 1) (.var 2)
    (.var 3) (.var 4) (.var 5)
  let v : Fin 6 → M := ![B, A, K, c, L, d]
  have hφ : φ.IsSigma0 := isSigma0_codedRowSumFormula _ _ _ _ _ _
  have hm : FOHolds φ v ↔ CodedRowSum B A K c L d :=
    holds_codedRowSumFormula_iff hM0 v (emptySetAssignment M) _ _ _ _ _ _
  have hn : FOHolds φ (e ∘ v) ↔
      CodedRowSum (e B) (e A) (e K) (e c) (e L) (e d) :=
    holds_codedRowSumFormula_iff hN0 (e ∘ v) (emptySetAssignment N) _ _ _ _ _ _
  exact hm.symm.trans ((he.delta0 hφ v).trans hn)

theorem rowSumPositive_iff (he : IsSigmaElementary l e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (L d B : M) :
    0 < seqAt L d B ↔ 0 < seqAt (e L) (e d) (e B) := by
  simpa only [he.map_zero, he.map_seqAt hM0 hN0] using he.lt_iff 0 (seqAt L d B)

end IsSigmaElementary

namespace WitnessSystem

def RowConcentrationAt {n : ℕ} (S : WitnessSystem n M) (k : ℕ) (K c L d : M) : Prop :=
  ∃ W H J r : M, S.IsRemaining W H ∧ CodedRowSum S.bound H K c J r ∧
    (k : M) * seqAt J r S.bound < seqAt L d S.bound

variable {n : ℕ} {e : M → N}

theorem rowConcentrationAt_map_iff (S : WitnessSystem (n + 1) M)
    (he : IsSigmaElementary (n + 2) e)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N) (k : ℕ) (K c L d : M) :
    S.RowConcentrationAt k K c L d ↔
      (S.map he).RowConcentrationAt k (e K) (e c) (e L) (e d) := by
  obtain ⟨ψ, hψ, hψiff⟩ := concentration_complexity.{u} S.formula S.isPi k
  let v : Fin (S.parameters + 6) → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (Fin.snoc S.values S.bound) S.code) K) c) L) d
  have hm : FOHolds ψ v ↔ S.RowConcentrationAt k K c L d :=
    hψiff M hM S.values S.bound S.code S.code_lt K c L d
  have hn : FOHolds ψ (e ∘ v) ↔
      (S.map he).RowConcentrationAt k (e K) (e c) (e L) (e d) := by
    simpa only [v, Fin.comp_snoc, RowConcentrationAt, IsRemaining, Rel, map] using
      hψiff N hN (e ∘ S.values) (e S.bound) (e S.code) (S.map he).code_lt
        (e K) (e c) (e L) (e d)
  exact hm.symm.trans ((he.sigma hψ v).trans hn)

end WitnessSystem

end Pigeonhole_Principle
