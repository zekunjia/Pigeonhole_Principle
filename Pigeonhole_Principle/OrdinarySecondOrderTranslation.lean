module

public import Pigeonhole_Principle.OrdinaryHenkinModelEquivalence
public import Pigeonhole_Principle.OrdinaryRelativeFullElimination
public import Pigeonhole_Principle.OracleMultitapeTheoryEquivalence

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open SecondOrderProof

universe u

noncomputable def ordinarySecondOrder : {m k : ℕ} → Formula m k → Formula m k
  | _, _, .arith φ => .arith (ordinaryEquivalent.{u} φ)
  | _, _, .imp φ ψ => .imp (ordinarySecondOrder φ) (ordinarySecondOrder ψ)
  | _, _, .allNumber φ => .allNumber (ordinarySecondOrder φ)
  | _, _, .allSet φ => .allSet (ordinarySecondOrder φ)

theorem ordinarySecondOrder_isOrdinary {m k : ℕ} (φ : Formula m k) :
    SecondOrderIsOrdinary (ordinarySecondOrder.{u} φ) := by
  induction φ with
  | arith φ => exact ordinaryEquivalent_isOrdinary φ
  | imp φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | allNumber φ ih => exact ih
  | allSet φ ih => exact ih

theorem holds_ordinarySecondOrder {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m k : ℕ} (φ : Formula m k)
    (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (ordinarySecondOrder.{u} φ).Holds v S 𝒮 ↔ φ.Holds v S 𝒮 := by
  induction φ with
  | arith φ => exact holds_ordinaryEquivalent hI φ v S
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v S) (ihψ v S)
  | allNumber φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x) S
  | allSet φ ih => exact forall_congr' fun X ↦ imp_congr Iff.rfl (ih v (Fin.snoc S X))

noncomputable def ordinaryRanSentence : Formula 0 0 :=
  ordinarySecondOrder.{u} ranSentence.{u}

theorem ordinaryRanSentence_isOrdinary : SecondOrderIsOrdinary ordinaryRanSentence.{u} :=
  ordinarySecondOrder_isOrdinary _

noncomputable def OrdinaryRCA0RANTheory : SecondOrderProof.Theory :=
  OrdinaryRCA0Theory ∪ {ordinaryRanSentence.{u}}

theorem ordinaryBaseTheory_subset_rca0RAN : OrdinaryBaseTheory ⊆ OrdinaryRCA0RANTheory.{u} :=
  fun _ h ↦ Or.inl (ordinaryBaseTheory_subset h)

theorem ordinaryRCA0RANTheory_isOrdinary {φ : Formula 0 0}
    (hφ : φ ∈ OrdinaryRCA0RANTheory.{u}) : SecondOrderIsOrdinary φ := by
  rcases hφ with hφ | hφ
  · exact ordinaryRCA0Theory_isOrdinary hφ
  · obtain rfl := hφ
    exact ordinaryRanSentence_isOrdinary

theorem holds_ordinaryRanSentence {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hR : ModelsRCA0 M 𝒮) :
    ordinaryRanSentence.{u}.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      Randomness.ModelsRAN M 𝒮 := by
  have hI : ModelsFirstOrderISigma 1 M := (modelsFirstOrderISigma_iff 1 M).mpr
    (modelsISigma_restrict_sets hR.2 (Set.empty_subset _))
  exact (holds_ordinarySecondOrder hI ranSentence.{u} Fin.elim0 Fin.elim0 𝒮).trans
    (SecondOrderProof.holds_ranSentence hR)

theorem holds_ordinaryRanSentence_multitape {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hR : ModelsRCA0 M 𝒮) :
    ordinaryRanSentence.{u}.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      OracleMultitape.ModelsRAN M 𝒮 :=
  (holds_ordinaryRanSentence hR).trans (OracleMultitape.modelsRAN_iff_arithmetic hR).symm

theorem modelsOrdinaryRCA0RANTheory_iff {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (𝒮 : Set (Set M)) :
    SecondOrderProof.ModelsTheory OrdinaryRCA0RANTheory.{u} M 𝒮 ↔
      ModelsRCA0 M 𝒮 ∧ OracleMultitape.ModelsRAN M 𝒮 := by
  rw [OrdinaryRCA0RANTheory, SecondOrderProof.modelsTheory_union_iff,
    modelsOrdinaryRCA0Theory_iff_rca0 hI]
  constructor
  · rintro ⟨hR, hRandom⟩
    exact ⟨hR, (holds_ordinaryRanSentence_multitape hR).mp (hRandom _ rfl)⟩
  · rintro ⟨hR, hRandom⟩
    refine ⟨hR, ?_⟩
    rintro φ (rfl : φ = ordinaryRanSentence.{u})
    exact (holds_ordinaryRanSentence_multitape hR).mpr hRandom

noncomputable def ordinarySeparatorSentence (φ : FOFormula 4) : Formula 0 0 :=
  ordinarySecondOrder.{u} (.arith (Randomness.SeparatorSyntax.sentence φ))

theorem ordinarySeparatorSentence_isOrdinary (φ : FOFormula 4) :
    SecondOrderIsOrdinary (ordinarySeparatorSentence.{u} φ) :=
  ordinarySecondOrder_isOrdinary _

theorem holds_ordinarySeparatorSentence {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (φ : FOFormula 4) (𝒮 : Set (Set M)) :
    (ordinarySeparatorSentence.{u} φ).Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      FOHolds (Randomness.SeparatorSyntax.sentence φ) (Fin.elim0 : Fin 0 → M) :=
  holds_ordinarySecondOrder hI (.arith (Randomness.SeparatorSyntax.sentence φ))
    Fin.elim0 Fin.elim0 𝒮

end Pigeonhole_Principle.OrdinaryRelative
