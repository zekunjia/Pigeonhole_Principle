module

public import Pigeonhole_Principle.FoundationCompletenessBridge

@[expose] public section

namespace Pigeonhole_Principle.FoundationBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof

universe u

@[instance_reducible] def arithmeticInterpretation (M : Type u) [ExpArith M] :
    Tarski.Structure language M where
  func
    | _, .zero, _ => 0
    | _, .one, _ => 1
    | _, .add, v => v 0 + v 1
    | _, .mul, v => v 0 * v 1
    | _, .exp2, v => ExpArith.exp2 (v 0)
  rel
    | _, .equal, v => v 0 = v 1
    | _, .le, v => v 0 ≤ v 1

attribute [local instance] arithmeticInterpretation

instance arithmeticInterpretationEq (M : Type u) [ExpArith M] : Tarski.Structure.Eq language M where
  eq _ _ := Iff.rfl

theorem rawStructure_evalTerm {M : Type u} [ExpArith M] {m : ℕ}
    (t : L2Term m) (v : Fin m → M) : (rawStructure M).evalTerm v t = t.eval v := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t s iht ihs => exact congrArg₂ (· + ·) iht ihs
  | mul t s iht ihs => exact congrArg₂ (· * ·) iht ihs
  | exp2 t iht => exact congrArg ExpArith.exp2 iht

theorem rawStructure_holdsWith {M : Type u} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) (S : Fin k → Set M) :
    (rawStructure M).HoldsWith φ v S ↔ φ.Holds v S := by
  induction φ with
  | falsum => rfl
  | eq t s => simp only [RawArithmetic.HoldsWith, L2Formula.holds_eq, rawStructure_evalTerm]
  | le t s => simp only [RawArithmetic.HoldsWith, L2Formula.holds_le, rawStructure_evalTerm]; rfl
  | mem j t => simp only [RawArithmetic.HoldsWith, L2Formula.holds_mem, rawStructure_evalTerm]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v S) (ihψ v S)
  | all φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x) S

theorem arithmetic_models_translateFormula {M : Type u} [ExpArith M] (φ : FOFormula 0) :
    M↓[language] ⊧ translateFormula φ ↔ FOHolds φ (Fin.elim0 : Fin 0 → M) :=
  (models_translateFormula φ).trans (rawStructure_holdsWith φ Fin.elim0 Fin.elim0)

theorem arithmetic_models_translatedTheory {M : Type u} [ExpArith M]
    (T : FirstOrderProof.Theory) :
    M↓[language] ⊧* translatedTheory T ↔ ModelsTheory T M := by
  constructor
  · intro h φ hφ
    exact (arithmetic_models_translateFormula φ).mp (h.models_set (Or.inl ⟨φ, hφ, rfl⟩))
  · intro h
    constructor
    rintro ψ (⟨φ, hφ, rfl⟩ | hψ)
    · exact (arithmetic_models_translateFormula φ).mpr (h φ hφ)
    · have hEq : M↓[language] ⊧* FFL.FirstOrder.Theory.Eq language := inferInstance
      exact hEq.models_set hψ

theorem calculusProvable_sound {T : FirstOrderProof.Theory} {φ : FOFormula 0}
    (h : CalculusProvable T φ) {M : Type u} [ExpArith M] (hM : ModelsTheory T M) :
    FOHolds φ (Fin.elim0 : Fin 0 → M) := by
  apply (arithmetic_models_translateFormula φ).mp
  exact FFL.FirstOrder.Theory.Proof.sound_proposition h
    ((arithmetic_models_translatedTheory T).mpr hM)

theorem calculusProvable_iff_semantic {T : FirstOrderProof.Theory} {φ : FOFormula 0}
    (hbase : ExpArithmeticTheory ⊆ T) :
    CalculusProvable T φ ↔
      ∀ (M : Type) [ExpArith M], ModelsTheory T M → FOHolds φ (Fin.elim0 : Fin 0 → M) :=
  ⟨fun h _ _ hM ↦ calculusProvable_sound h hM, calculusProvable_of_semantic hbase⟩

theorem not_calculusProvable_of_countermodel {T : FirstOrderProof.Theory} {φ : FOFormula 0}
    {M : Type u} [ExpArith M] (hM : ModelsTheory T M)
    (hφ : ¬FOHolds φ (Fin.elim0 : Fin 0 → M)) : ¬CalculusProvable T φ :=
  fun h ↦ hφ (calculusProvable_sound h hM)

theorem not_calculusProvesTheory_of_countermodel {T U : FirstOrderProof.Theory}
    {M : Type u} [ExpArith M] (hM : ModelsTheory T M)
    (hU : ¬ModelsTheory U M) : ¬CalculusProvesTheory T U := by
  intro h
  apply hU
  intro φ hφ
  exact calculusProvable_sound (h φ hφ) hM

theorem calculusProvable_of_naturalDeduction {T : FirstOrderProof.Theory} {φ : FOFormula 0}
    (hbase : ExpArithmeticTheory ⊆ T) (h : FirstOrderProof.Provable T φ) :
    CalculusProvable T φ := by
  apply calculusProvable_of_semantic hbase
  intro M _ hM
  exact h.sound hM

end Pigeonhole_Principle.FoundationBridge
