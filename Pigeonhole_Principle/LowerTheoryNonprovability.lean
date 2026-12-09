module

public import Pigeonhole_Principle.WPHPSentenceSyntax
public import Pigeonhole_Principle.TheoryNonprovability
public import Pigeonhole_Principle.WeakPigeonholeRamseyCountermodels

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

def LowerTheory (n : ℕ) : Theory := ISigmaTheory n ∪ WPHPTheory.{u} (n + 1)

theorem modelsLowerTheory_iff {M : Type u} [ExpArith M] (n : ℕ) :
    ModelsTheory (LowerTheory.{u} n) M ↔
      ModelsFirstOrderISigma n M ∧ ModelsWPHP (n + 1) M := by
  constructor
  · intro h
    have hI : ModelsFirstOrderISigma n M :=
      (modelsISigmaTheory_iff n M).mp (fun φ hφ ↦ h φ (Or.inl hφ))
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    exact ⟨hI, (modelsWPHPTheory_iff hI0 (n + 1)).mp
      (fun φ hφ ↦ h φ (Or.inr hφ))⟩
  · rintro ⟨hI, hW⟩ φ (hφ | hφ)
    · exact (modelsISigmaTheory_iff n M).mpr hI φ hφ
    · have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
      exact (modelsWPHPTheory_iff hI0 (n + 1)).mpr hW φ hφ

theorem weakPigeonhole_does_not_prove_higherRamsey (n : ℕ) (hn : 0 < n)
    (r : ℕ) (hr : 2 ≤ r) (k : ℕ) (hk : 2 ≤ k) :
    ¬ ProvesTheory (LowerTheory.{0} n) (FixedColorRamseyTheory.{0} r k (n + 1)) := by
  obtain ⟨K, arith, _hCount, hI, hW, hnot⟩ := Pigeonhole_Principle.exists_weakPigeonhole_without_higherRamsey n hn
  let : ExpArith K := arith
  have hI0 : ModelsISigma 0 K ∅ := (modelsFirstOrderISigma_iff 0 K).mp hI.zero
  have hT : ModelsTheory (LowerTheory.{0} n) K := (modelsLowerTheory_iff n).mpr ⟨hI, hW⟩
  apply not_provesTheory_of_countermodel hT
  intro hF
  have hkM : (2 : K) ≤ (k : K) := by exact_mod_cast hk
  exact hnot r hr (k : K) hkM ((modelsFixedColorRamseyTheory_iff hI0 r k (n + 1)).mp hF)

/-- Over IΣₙ, weak pigeonhole for Σₙ₊₁ formulas does not prove finite Ramsey for Σₙ₊₁
two-colorings of pairs. -/
theorem weakPigeonhole_does_not_prove_pairRamsey (n : ℕ) (hn : 0 < n) :
    ¬ ProvesTheory (LowerTheory.{0} n) (FixedColorRamseyTheory.{0} 2 2 (n + 1)) :=
  weakPigeonhole_does_not_prove_higherRamsey n hn 2 le_rfl 2 le_rfl

theorem exists_pairRamsey_instance_unprovable_from_weakPigeonhole (n : ℕ) (hn : 0 < n) :
    ∃ (p : ℕ) (θ : FOFormula (p + 3)), θ.IsSigma (n + 1) ∧
      ¬ Provable (LowerTheory.{0} n)
        (RamseySentences.fixedColorSentence.{0} (p := p) (r := 2) θ 2) := by
  classical
  by_contra h
  apply weakPigeonhole_does_not_prove_pairRamsey n hn
  rintro ψ ⟨p, θ, hθ, rfl⟩
  by_contra hp
  exact h ⟨p, θ, hθ, hp⟩

theorem lowerTheory_consistent (n : ℕ) (hn : 0 < n) : Consistent (LowerTheory.{0} n) := by
  obtain ⟨K, arith, _hCount, hI, hW, _hnot⟩ := Pigeonhole_Principle.exists_weakPigeonhole_without_higherRamsey n hn
  let : ExpArith K := arith
  exact consistent_of_model ((modelsLowerTheory_iff n).mpr ⟨hI, hW⟩)

end Pigeonhole_Principle.FirstOrderProof
