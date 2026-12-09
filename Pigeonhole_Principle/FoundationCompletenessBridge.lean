module

public import Pigeonhole_Principle.FoundationSyntaxTranslation
public import Foundation.FirstOrder.LK.Completeness.CounterModel

@[expose] public section

namespace Pigeonhole_Principle.FoundationBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof

def translatedTheory (T : FirstOrderProof.Theory) : FFL.FirstOrder.Theory language :=
  translateFormula '' T ∪ FFL.FirstOrder.Theory.Eq language

def CalculusProvable (T : FirstOrderProof.Theory) (φ : FOFormula 0) : Prop :=
  Nonempty (FFL.FirstOrder.Theory.Proof (translatedTheory T) (translateFormula φ))

def CalculusProvesTheory (T U : FirstOrderProof.Theory) : Prop :=
  ∀ φ ∈ U, CalculusProvable T φ

theorem raw_models_of_models {M : Type*} [Nonempty M] [Tarski.Structure language M]
    [Tarski.Structure.Eq language M] {T : FirstOrderProof.Theory}
    (hM : M↓[language] ⊧* translatedTheory T) : (rawStructure M).Models T := by
  intro φ hφ
  apply (models_translateFormula φ).mp
  exact hM.models_set (Or.inl ⟨φ, hφ, rfl⟩)

theorem calculusProvable_of_semantic {T : FirstOrderProof.Theory} {φ : FOFormula 0}
    (hbase : ExpArithmeticTheory ⊆ T)
    (hsemantic : ∀ (M : Type) [ExpArith M], ModelsTheory T M → FOHolds φ (Fin.elim0 : Fin 0 → M)) :
    CalculusProvable T φ := by
  apply FFL.FirstOrder.Theory.Proof.small_complete
  apply (consequence_iff_eq_of_models_eq (T := translatedTheory T) (fun M _ _ hM ↦
    Semantics.ModelsSet.of_subset hM (fun _ h ↦ Or.inr h))).mpr
  intro M _ _ _ hM
  have hraw := raw_models_of_models hM
  have hlaws := (rawStructure M).laws_of_models (fun ψ hψ ↦ hraw ψ (hbase hψ))
  let := hlaws.expArith
  have hT : ModelsTheory T M := by
    intro ψ hψ
    exact ((rawStructure M).holds_expArith hlaws ψ Fin.elim0).mpr (hraw ψ hψ)
  apply (models_translateFormula φ).mpr
  exact ((rawStructure M).holds_expArith hlaws φ Fin.elim0).mp (hsemantic M hT)

theorem calculusProvesTheory_of_semantic {T U : FirstOrderProof.Theory}
    (hbase : ExpArithmeticTheory ⊆ T)
    (hsemantic : ∀ (M : Type) [ExpArith M], ModelsTheory T M → ModelsTheory U M) :
    CalculusProvesTheory T U := by
  intro φ hφ
  apply calculusProvable_of_semantic hbase
  intro M _ hM
  exact hsemantic M hM φ hφ

end Pigeonhole_Principle.FoundationBridge
