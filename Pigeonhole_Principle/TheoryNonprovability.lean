module

public import Pigeonhole_Principle.ArithmeticTheorySyntax
public import Pigeonhole_Principle.RamseySentenceSyntax
public import Pigeonhole_Principle.PairsVersusTriples

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

def RamseyTheory (r n : ℕ) : Theory :=
  {ψ | ∃ (p : ℕ) (θ : FOFormula (p + r + 1)),
    θ.IsSigma n ∧ ψ = RamseySentences.sentence.{u} θ}

def FixedColorRamseyTheory (r k n : ℕ) : Theory :=
  {ψ | ∃ (p : ℕ) (θ : FOFormula (p + r + 1)),
    θ.IsSigma n ∧ ψ = RamseySentences.fixedColorSentence.{u} θ k}

theorem modelsRamseyTheory_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (r n : ℕ) :
    ModelsTheory (RamseyTheory.{u} r n) M ↔ ModelsFRT r n M := by
  constructor
  · intro h p θ hθ
    exact (RamseySentences.holds_sentence hI0 θ).mp (h _ ⟨p, θ, hθ, rfl⟩)
  · rintro h ψ ⟨p, θ, hθ, rfl⟩
    exact (RamseySentences.holds_sentence hI0 θ).mpr (h θ hθ)

theorem modelsFixedColorRamseyTheory_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (r k n : ℕ) :
    ModelsTheory (FixedColorRamseyTheory.{u} r k n) M ↔ ModelsFRTFixedColors r n M (k : M) := by
  constructor
  · intro h p θ hθ
    exact (RamseySentences.holds_fixedColorSentence hI0 θ k).mp (h _ ⟨p, θ, hθ, rfl⟩)
  · rintro h ψ ⟨p, θ, hθ, rfl⟩
    exact (RamseySentences.holds_fixedColorSentence hI0 θ k).mpr (h θ hθ)

def PairTheory (n : ℕ) : Theory := ISigmaTheory n ∪ RamseyTheory.{u} 2 (n + 1)

theorem modelsPairTheory_iff {M : Type u} [ExpArith M] (n : ℕ) :
    ModelsTheory (PairTheory.{u} n) M ↔
      ModelsFirstOrderISigma n M ∧ ModelsFRT 2 (n + 1) M := by
  constructor
  · intro h
    have hI : ModelsFirstOrderISigma n M :=
      (modelsISigmaTheory_iff n M).mp (fun φ hφ ↦ h φ (Or.inl hφ))
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    exact ⟨hI, (modelsRamseyTheory_iff hI0 2 (n + 1)).mp
      (fun φ hφ ↦ h φ (Or.inr hφ))⟩
  · rintro ⟨hI, hF⟩ φ (hφ | hφ)
    · exact (modelsISigmaTheory_iff n M).mpr hI φ hφ
    · have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
      exact (modelsRamseyTheory_iff hI0 2 (n + 1)).mpr hF φ hφ

theorem exists_tripleRamsey_instance_unprovable_from_pairRamsey (n : ℕ) (hn : 1 ≤ n) :
    ∃ θ : FOFormula 5, θ.IsSigma (n + 1) ∧
      ¬ Provable (PairTheory.{0} n) (RamseySentences.fixedColorSentence.{0} (p := 1) (r := 3) θ 2) := by
  obtain ⟨N, hArith, _hCount, hI, hPairs, _hTriples, θ, hθ, a, hbad⟩ :=
    Pigeonhole_Principle.exists_pairRamsey_without_tripleRamsey_fixed_formula n hn
  let : ExpArith N := hArith
  have hI0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hI.zero
  have hT : ModelsTheory (PairTheory.{0} n) N := (modelsPairTheory_iff n).mpr ⟨hI, hPairs⟩
  refine ⟨θ, hθ, not_provable_of_countermodel hT ?_⟩
  intro hsentence
  obtain ⟨b, hb⟩ := (RamseySentences.holds_fixedColorSentence
    (p := 1) (r := 3) hI0 θ 2).mp hsentence a
  obtain ⟨p, hp, hnone⟩ := hbad b
  obtain ⟨c, i, hi, hhom⟩ := hb ![p] hp
  exact hnone c i hi hhom

/-- Over IΣₙ, finite Ramsey for Σₙ₊₁ colorings of pairs does not prove finite Ramsey for Σₙ₊₁
two-colorings of triples. -/
theorem pairRamsey_does_not_prove_tripleRamsey (n : ℕ) (hn : 1 ≤ n) :
    ¬ ProvesTheory (PairTheory.{0} n) (FixedColorRamseyTheory.{0} 3 2 (n + 1)) := by
  obtain ⟨θ, hθ, hnot⟩ := exists_tripleRamsey_instance_unprovable_from_pairRamsey n hn
  exact fun h ↦ hnot (h _ ⟨1, θ, hθ, rfl⟩)

theorem pairTheory_consistent (n : ℕ) (hn : 1 ≤ n) : Consistent (PairTheory.{0} n) := by
  obtain ⟨N, hArith, _hCount, hI, hPairs, _hTriples⟩ := Pigeonhole_Principle.exists_pairRamsey_without_tripleRamsey n hn
  let : ExpArith N := hArith
  exact consistent_of_model ((modelsPairTheory_iff n).mpr ⟨hI, hPairs⟩)

end Pigeonhole_Principle.FirstOrderProof
