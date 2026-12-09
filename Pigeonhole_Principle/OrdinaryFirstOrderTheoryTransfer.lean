module

public import Pigeonhole_Principle.OrdinaryHenkinTheoryEquivalence
public import Pigeonhole_Principle.FoundationSoundnessBridge

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open SecondOrderProof

universe u

noncomputable def ordinaryFirstOrderSentence (φ : FOFormula 0) : Formula 0 0 :=
  .arith (ordinaryEquivalent.{u} φ)

noncomputable def ordinaryFirstOrderTheory (T : FirstOrderProof.Theory) : SecondOrderProof.Theory :=
  OrdinaryBaseTheory ∪ ordinaryFirstOrderSentence.{u} '' T

theorem ordinaryFirstOrderSentence_isOrdinary (φ : FOFormula 0) :
    SecondOrderIsOrdinary (ordinaryFirstOrderSentence.{u} φ) :=
  ordinaryEquivalent_isOrdinary φ

theorem ordinaryFirstOrderTheory_isOrdinary {T : FirstOrderProof.Theory}
    {φ : Formula 0 0} (hφ : φ ∈ ordinaryFirstOrderTheory.{u} T) : SecondOrderIsOrdinary φ := by
  rcases hφ with ⟨ψ, hψ, rfl⟩ | ⟨ψ, _, rfl⟩
  · exact ordinaryArithmeticTheory_isOrdinary hψ
  · exact ordinaryFirstOrderSentence_isOrdinary ψ

theorem ordinaryBaseTheory_subset_firstOrder (T : FirstOrderProof.Theory) :
    OrdinaryBaseTheory ⊆ ordinaryFirstOrderTheory.{u} T := fun _ h ↦ Or.inl h

theorem holds_ordinaryFirstOrderSentence {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (φ : FOFormula 0) (𝒮 : Set (Set M)) :
    (ordinaryFirstOrderSentence.{u} φ).Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 ↔
      FOHolds φ (Fin.elim0 : Fin 0 → M) :=
  holds_ordinaryEquivalent hI φ Fin.elim0 Fin.elim0

theorem models_ordinaryFirstOrderTheory_iff {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (T : FirstOrderProof.Theory) (𝒮 : Set (Set M)) :
    SecondOrderProof.ModelsTheory (ordinaryFirstOrderTheory.{u} T) M 𝒮 ↔
      FirstOrderProof.ModelsTheory T M := by
  constructor
  · intro h φ hφ
    exact (holds_ordinaryFirstOrderSentence hI φ 𝒮).mp (h _ (Or.inr ⟨φ, hφ, rfl⟩))
  · intro h φ hφ
    rcases hφ with hφ | ⟨ψ, hψ, rfl⟩
    · exact (modelsOrdinaryBaseTheory_iff 𝒮).mpr (modelsOrdinaryArithmeticTheory hI) φ hφ
    · exact (holds_ordinaryFirstOrderSentence hI ψ 𝒮).mpr (h ψ hψ)

end Pigeonhole_Principle.OrdinaryRelative

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open FFL FFL.FirstOrder OrdinaryRelative

theorem calculusProvable_firstOrder_iff {T : FirstOrderProof.Theory}
    (hbase : FirstOrderProof.ISigmaTheory 1 ⊆ T) (φ : FOFormula 0) :
    CalculusProvable (ordinaryFirstOrderTheory.{0} T) (ordinaryFirstOrderSentence.{0} φ) ↔
      FoundationBridge.CalculusProvable T φ := by
  constructor
  · intro h
    apply FoundationBridge.calculusProvable_of_semantic (fun _ hψ ↦ hbase (Or.inl hψ))
    intro M _ hM
    have hI : ModelsFirstOrderISigma 1 M := (FirstOrderProof.modelsISigmaTheory_iff 1 M).mp
      (fun ψ hψ ↦ hM ψ (hbase hψ))
    apply (holds_ordinaryFirstOrderSentence hI φ (∅ : Set (Set M))).mp
    exact calculusProvable_sound h (fun _ hψ ↦ ordinaryFirstOrderTheory_isOrdinary hψ)
      (ordinaryFirstOrderSentence_isOrdinary φ)
      ((models_ordinaryFirstOrderTheory_iff hI T ∅).mpr hM)
  · intro h
    apply calculusProvable_of_semantic (ordinaryBaseTheory_subset_firstOrder T)
      (fun _ hψ ↦ ordinaryFirstOrderTheory_isOrdinary hψ) (ordinaryFirstOrderSentence_isOrdinary φ)
    intro M _ 𝒮 hI hM
    exact (holds_ordinaryFirstOrderSentence hI φ 𝒮).mpr
      (FoundationBridge.calculusProvable_sound h ((models_ordinaryFirstOrderTheory_iff hI T 𝒮).mp hM))

theorem transfer_calculusProvesTheory {T U : FirstOrderProof.Theory}
    (h : FoundationBridge.CalculusProvesTheory T U) :
    CalculusProvesTheory (ordinaryFirstOrderTheory.{0} T) (ordinaryFirstOrderTheory.{0} U) := by
  apply calculusProvesTheory_of_semantic (ordinaryBaseTheory_subset_firstOrder T)
    (fun _ hψ ↦ ordinaryFirstOrderTheory_isOrdinary hψ)
    (fun _ hψ ↦ ordinaryFirstOrderTheory_isOrdinary hψ)
  intro M _ 𝒮 hI hM
  apply (models_ordinaryFirstOrderTheory_iff hI U 𝒮).mpr
  intro φ hφ
  exact FoundationBridge.calculusProvable_sound (h φ hφ)
    ((models_ordinaryFirstOrderTheory_iff hI T 𝒮).mp hM)

theorem translated_provesTheory {T U : SecondOrderProof.Theory}
    (h : CalculusProvesTheory T U) : translatedTheory T ⊢* translatedTheory U := by
  rintro ψ ((⟨φ, hφ, rfl⟩ | hsort) | heq)
  · exact h φ hφ
  · exact Entailment.by_axm (Or.inl (Or.inr hsort))
  · exact Entailment.by_axm (Or.inr heq)

theorem deductiveClosure_eq_of_mutual {T U : SecondOrderProof.Theory}
    (hTU : CalculusProvesTheory T U) (hUT : CalculusProvesTheory U T) :
    (translatedTheory T).theory = (translatedTheory U).theory := by
  ext ψ
  change (translatedTheory T ⊢ ψ) ↔ (translatedTheory U ⊢ ψ)
  exact ⟨FFL.FirstOrder.Theory.Proof.cut (translated_provesTheory hUT),
    FFL.FirstOrder.Theory.Proof.cut (translated_provesTheory hTU)⟩

end Pigeonhole_Principle.OrdinaryHenkinBridge
