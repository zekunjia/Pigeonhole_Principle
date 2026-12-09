module

public import Pigeonhole_Principle.SecondOrderArithmeticTheories
public import Pigeonhole_Principle.RandomnessSentenceMatrix

@[expose] public section

namespace Pigeonhole_Principle.SecondOrderProof

universe u

noncomputable def ranSentence : Formula 0 0 :=
  .allSet (.exSet (.arith Randomness.SentenceMatrix.randomFormula.{u}))

theorem holds_ranSentence {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hR : ModelsRCA0 M 𝒮) :
    ranSentence.{u}.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      Randomness.ModelsRAN M 𝒮 := by
  have henv (Z Y : Set M) : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Set M) Z) Y =
      ![Z, Y] := by
    ext j
    fin_cases j <;> rfl
  simp only [ranSentence, Formula.holds_allSet, Formula.holds_exSet,
    Formula.holds_arith, henv]
  constructor
  · intro h Z hZ
    rcases h Z hZ with ⟨Y, hY, hrandom⟩
    exact ⟨Y, hY, (Randomness.SentenceMatrix.randomFormula_iff_sourceRandom hR hZ hY).mp
      hrandom⟩
  · intro h Z hZ
    rcases h Z hZ with ⟨Y, hY, hrandom⟩
    exact ⟨Y, hY, (Randomness.SentenceMatrix.randomFormula_iff_sourceRandom hR hZ hY).mpr
      hrandom⟩

noncomputable def RCA0RANTheory : Theory := RCA0Theory ∪ {ranSentence.{u}}

theorem arithmeticTheory_subset_rca0RAN : ArithmeticTheory ⊆ RCA0RANTheory.{u} :=
  fun _ h ↦ Or.inl (arithmeticTheory_subset_rca0 h)

theorem modelsRCA0RANTheory_iff {M : Type u} [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsTheory RCA0RANTheory.{u} M 𝒮 ↔
      ModelsRCA0 M 𝒮 ∧ Randomness.ModelsRAN M 𝒮 := by
  rw [RCA0RANTheory, modelsTheory_union_iff]
  constructor
  · rintro ⟨hR, hRandom⟩
    have hR' := (modelsRCA0Theory_iff 𝒮).mp hR
    exact ⟨hR', (holds_ranSentence hR').mp (hRandom _ rfl)⟩
  · rintro ⟨hR, hRandom⟩
    refine ⟨(modelsRCA0Theory_iff 𝒮).mpr hR, ?_⟩
    rintro φ (rfl : φ = ranSentence.{u})
    exact (holds_ranSentence hR).mpr hRandom

end Pigeonhole_Principle.SecondOrderProof
