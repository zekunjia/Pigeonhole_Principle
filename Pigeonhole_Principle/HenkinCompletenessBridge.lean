module

public import Pigeonhole_Principle.HenkinTranslationSemantics
public import Foundation.FirstOrder.LK.Completeness.CounterModel

@[expose] public section

namespace Pigeonhole_Principle.HenkinBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof

def translatedTheory (T : SecondOrderProof.Theory) : FFL.FirstOrder.Theory language :=
  (translateSentence '' T ∪ sortTheory) ∪ FFL.FirstOrder.Theory.Eq language

def CalculusProvable (T : SecondOrderProof.Theory) (φ : SecondOrderProof.Formula 0 0) : Prop :=
  Nonempty (FFL.FirstOrder.Theory.Proof (translatedTheory T) (translateSentence φ))

def CalculusProvesTheory (T U : SecondOrderProof.Theory) : Prop :=
  ∀ φ ∈ U, CalculusProvable T φ

theorem calculusProvable_of_semantic {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0}
    (hbase : SecondOrderProof.ArithmeticTheory ⊆ T)
    (hsemantic : ∀ (M : Type) [ExpArith M] (𝒮 : Set (Set M)),
      SecondOrderProof.ModelsTheory T M 𝒮 →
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
    (models_translateSentence hs ψ).mp
      (hU.models_set (Or.inl (Or.inl ⟨ψ, hψ, rfl⟩)))
  have ha : (rawArithmetic U hs).Models FirstOrderProof.ExpArithmeticTheory := by
    intro ψ hψ
    exact hraw (.arith ψ) (hbase ⟨ψ, hψ, rfl⟩)
  have hlaws := (rawArithmetic U hs).laws_of_models ha
  let := hlaws.expArith
  have hT : SecondOrderProof.ModelsTheory T (NumberDomain U) (secondOrderDomain U) := by
    intro ψ hψ
    exact (ψ.holds_expArith (rawArithmetic U hs) hlaws Fin.elim0 Fin.elim0
      (secondOrderDomain U)).mpr (hraw ψ hψ)
  apply (models_translateSentence hs φ).mpr
  exact (φ.holds_expArith (rawArithmetic U hs) hlaws Fin.elim0 Fin.elim0
    (secondOrderDomain U)).mp (hsemantic (NumberDomain U) (secondOrderDomain U) hT)

theorem calculusProvesTheory_of_semantic {T V : SecondOrderProof.Theory}
    (hbase : SecondOrderProof.ArithmeticTheory ⊆ T)
    (hsemantic : ∀ (M : Type) [ExpArith M] (𝒮 : Set (Set M)),
      SecondOrderProof.ModelsTheory T M 𝒮 → SecondOrderProof.ModelsTheory V M 𝒮) :
    CalculusProvesTheory T V := by
  intro φ hφ
  apply calculusProvable_of_semantic hbase
  intro M _ 𝒮 hM
  exact hsemantic M 𝒮 hM φ hφ

end Pigeonhole_Principle.HenkinBridge
