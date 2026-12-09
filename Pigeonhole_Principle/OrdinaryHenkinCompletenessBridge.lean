module

public import Pigeonhole_Principle.OrdinaryHenkinTranslationSemantics
public import Foundation.FirstOrder.LK.Completeness.CounterModel

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof OrdinaryRelative

def translatedTheory (T : SecondOrderProof.Theory) : FFL.FirstOrder.Theory language :=
  (translateSentence '' T ∪ sortTheory) ∪ FFL.FirstOrder.Theory.Eq language

def CalculusProvable (T : SecondOrderProof.Theory) (φ : SecondOrderProof.Formula 0 0) : Prop :=
  Nonempty (FFL.FirstOrder.Theory.Proof (translatedTheory T) (translateSentence φ))

def CalculusProvesTheory (T U : SecondOrderProof.Theory) : Prop :=
  ∀ φ ∈ U, CalculusProvable T φ

theorem calculusProvable_of_semantic {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0}
    (hbase : OrdinaryBaseTheory ⊆ T)
    (hordinary : ∀ ψ ∈ T, SecondOrderIsOrdinary ψ)
    (hφ : SecondOrderIsOrdinary φ)
    (hsemantic : ∀ (M : Type) [ExpArith M] (𝒮 : Set (Set M)),
      ModelsFirstOrderISigma 1 M → SecondOrderProof.ModelsTheory T M 𝒮 →
        φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮) :
    CalculusProvable T φ := by
  apply FFL.FirstOrder.Theory.Proof.small_complete
  apply (consequence_iff_eq_of_models_eq (T := translatedTheory T) (fun U _ _ hU ↦
    Semantics.ModelsSet.of_subset hU (fun _ h ↦ Or.inr h))).mpr
  intro U _ _ _ hU
  have hs : SortLaws U := sortLaws_of_models U
    (Semantics.ModelsSet.of_subset hU (fun _ h ↦ Or.inl (Or.inr h)))
  have hraw (ψ : SecondOrderProof.Formula 0 0) (hψ : ψ ∈ T) :
      ψ.rawHolds (rawArithmetic U hs) Fin.elim0 Fin.elim0 (secondOrderDomain U) :=
    (models_translateSentence hs ψ (hordinary ψ hψ)).mp
      (hU.models_set (Or.inl (Or.inl ⟨ψ, hψ, rfl⟩)))
  have ha : (rawArithmetic U hs).Models OrdinaryArithmeticTheory := by
    intro ψ hψ
    exact hraw (.arith ψ) (hbase ⟨ψ, hψ, rfl⟩)
  let _ := RawOrdinaryArithmetic.expansion (rawArithmetic U hs) ha
  have hI : ModelsFirstOrderISigma 1 (NumberDomain U) :=
    RawOrdinaryArithmetic.expansion_modelsISigma (rawArithmetic U hs) ha
  have hT : SecondOrderProof.ModelsTheory T (NumberDomain U) (secondOrderDomain U) := by
    intro ψ hψ
    exact (RawOrdinaryArithmetic.secondOrder_holds_expansion (rawArithmetic U hs) ha
      (hordinary ψ hψ) Fin.elim0 Fin.elim0 (secondOrderDomain U)).mpr (hraw ψ hψ)
  apply (models_translateSentence hs φ hφ).mpr
  exact (RawOrdinaryArithmetic.secondOrder_holds_expansion (rawArithmetic U hs) ha hφ
    Fin.elim0 Fin.elim0 (secondOrderDomain U)).mp
      (hsemantic (NumberDomain U) (secondOrderDomain U) hI hT)

theorem calculusProvesTheory_of_semantic {T V : SecondOrderProof.Theory}
    (hbase : OrdinaryBaseTheory ⊆ T)
    (hordinaryT : ∀ ψ ∈ T, SecondOrderIsOrdinary ψ)
    (hordinaryV : ∀ ψ ∈ V, SecondOrderIsOrdinary ψ)
    (hsemantic : ∀ (M : Type) [ExpArith M] (𝒮 : Set (Set M)),
      ModelsFirstOrderISigma 1 M → SecondOrderProof.ModelsTheory T M 𝒮 →
        SecondOrderProof.ModelsTheory V M 𝒮) :
    CalculusProvesTheory T V := by
  intro φ hφ
  apply calculusProvable_of_semantic hbase hordinaryT (hordinaryV φ hφ)
  intro M _ 𝒮 hI hM
  exact hsemantic M 𝒮 hI hM φ hφ

end Pigeonhole_Principle.OrdinaryHenkinBridge
