module

public import Pigeonhole_Principle.PartitionWidthTransferFormulas
public import Pigeonhole_Principle.CertifiedTableResults
public import Pigeonhole_Principle.UniversalWitnessSystems
public import Pigeonhole_Principle.ColoringDomainFormulas

@[expose] public section

namespace Pigeonhole_Principle.PartitionWidthTransfer

open ExpArith ComparisonFormula

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]
  {n p : ℕ} {e : M → N}

theorem exists_simultaneous_pairWitnessTable
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (v : Fin p → M) (s B : M) :
    ∃ T : M, IsPairWitnessTable ρ v s B T ∧
      IsPairWitnessTable ρ (e ∘ v) (e s) (e B) (e T) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  obtain ⟨A, hA⟩ := exists_fullIntervalCode hM0 (pairIndexBound s)
  obtain ⟨α, ψ, _hα, hψ, hspec⟩ := exists_uniform_certified_table_formula.{u} ρ hρ
  have hm := hspec M hM v (pairIndexBound s) A B
  obtain ⟨T, C, hT⟩ := hm.2.2.2
  have hsource := hm.2.2.1 T C hT
  have hsyntax := (he.pi_of_le (Nat.le_succ (n + 1)) hψ
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v
      (pairIndexBound s)) A) B) T) C)).mp ((hm.2.1 T C).mpr hT)
  have hn := hspec N hN (e ∘ v) (e (pairIndexBound s)) (e A) (e B)
  have htarget : ExactWitnessTable ρ (e ∘ v) (e (pairIndexBound s)) (e A) (e B) (e T) := by
    apply hn.2.2.1 (e T) (e C)
    apply (hn.2.1 (e T) (e C)).mp
    simpa only [Fin.comp_snoc] using hsyntax
  have hAN := (he.fullIntervalCode_iff hM0 hN0 (pairIndexBound s) A).mp hA
  refine ⟨T, ?_, ?_⟩
  · intro x hx y hy z hz
    have hxy := unorderedPair_lt_bound hM0 hx hy
    exact hsource.2 _ hxy (hA.2 _ hxy) z hz
  · intro x hx y hy z hz
    have hxy : unorderedPair x y < e (pairIndexBound s) := by
      rw [he.map_pairIndexBound]
      exact unorderedPair_lt_bound hN0 hx hy
    exact htarget.2 _ hxy (hAN.2 _ hxy) z hz

theorem table_transitive_transfer {k : ℕ} (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (s T B : M)
    (h : ∀ C ≤ B, ∀ x < s, ∀ y < s, ∀ z < s,
      TableCutoff T C x y → TableCutoff T C y z → TableCutoff T C x z) :
    ∀ C ≤ e B, ∀ x < e s, ∀ y < e s, ∀ z < e s,
      TableCutoff (e T) C x y → TableCutoff (e T) C y z →
        TableCutoff (e T) C x z := by
  let φ : FOFormula 3 := .bdAllLe (.var 2)
    (tableTransitiveFormula (.var 0) (.var 1) (.var 3))
  have hφ : φ.IsSigma0 := .bdAllLe _ (isSigma0_tableTransitiveFormula _ _ _)
  have hm : FOHolds φ ![s, T, B] := by
    simpa [FOHolds, φ, holds_tableTransitiveFormula_iff hM0] using h
  have ht := (he.delta0 hφ ![s, T, B]).mp hm
  have hv : e ∘ ![s, T, B] = ![e s, e T, e B] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at ht
  simpa [FOHolds, φ, holds_tableTransitiveFormula_iff hN0] using ht

theorem table_width_transfer {k : ℕ} (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (s T B b : M)
    (h : ∀ C ≤ B, ∃ A : M, IsClassRepresentatives s (TableCutoff T C) A ∧
      cardMask s A ≤ b) :
    ∀ C ≤ e B, ∃ A : N, IsClassRepresentatives (e s) (TableCutoff (e T) C) A ∧
      cardMask (e s) A ≤ e b := by
  let φ : FOFormula 4 := .bdAllLe (.var 2)
    (tableWidthFormula (.var 0) (.var 1) (.var 4) (.var 3))
  have hφ : φ.IsSigma0 := .bdAllLe _ (isSigma0_tableWidthFormula _ _ _ _)
  have hm : FOHolds φ ![s, T, B, b] := by
    simpa [FOHolds, φ, holds_tableWidthFormula_iff hM0] using h
  have ht := (he.delta0 hφ ![s, T, B, b]).mp hm
  have hv : e ∘ ![s, T, B, b] = ![e s, e T, e B, e b] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at ht
  simpa [FOHolds, φ, holds_tableWidthFormula_iff hN0] using ht

end Pigeonhole_Principle.PartitionWidthTransfer
