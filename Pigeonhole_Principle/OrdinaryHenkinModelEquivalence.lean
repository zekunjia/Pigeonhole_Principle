module

public import Pigeonhole_Principle.OrdinaryHenkinArithmetic
public import Pigeonhole_Principle.OrdinaryRelativeElimination

@[expose] public section

namespace Pigeonhole_Principle.RawOrdinaryArithmetic

open FFL FFL.FirstOrder FirstOrderProof OrdinaryRelative

universe u

@[instance_reducible] noncomputable def rawOfExpArith (M : Type u) [ExpArith M] : RawArithmetic M where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  exp2 := ExpArith.exp2
  le := (· ≤ ·)

theorem rawOfExpArith_eval {M : Type u} [ExpArith M] {m : ℕ}
    (t : L2Term m) (v : Fin m → M) :
    (rawOfExpArith M).evalTerm v t = t.eval v := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t s iht ihs => exact congrArg₂ (· + ·) iht ihs
  | mul t s iht ihs => exact congrArg₂ (· * ·) iht ihs
  | exp2 t ih => exact congrArg ExpArith.exp2 ih

theorem rawOfExpArith_holds {M : Type u} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) (S : Fin k → Set M) :
    (rawOfExpArith M).HoldsWith φ v S ↔ φ.Holds v S := by
  induction φ with
  | falsum => rfl
  | eq t s => simp only [RawArithmetic.HoldsWith, L2Formula.holds_eq, rawOfExpArith_eval]
  | le t s =>
      change (rawOfExpArith M).evalTerm v t ≤ (rawOfExpArith M).evalTerm v s ↔ _
      rw [rawOfExpArith_eval, rawOfExpArith_eval, L2Formula.holds_le]
  | mem j t => simp only [RawArithmetic.HoldsWith, L2Formula.holds_mem, rawOfExpArith_eval]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v S) (ihψ v S)
  | all φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x) S

theorem ordinaryStructure_rawOfExpArith (M : Type u) [ExpArith M] :
    ordinaryStructure (rawOfExpArith M) = OrdinaryArithmetic.reduct M := by
  unfold ordinaryStructure rawOfExpArith OrdinaryArithmetic.reduct
  congr 1
  congr 1
  funext x y
  exact propext not_le

theorem rawOfExpArith_modelsOrdinaryBase {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) :
    (rawOfExpArith M).Models OrdinaryArithmeticTheory := by
  apply (models_ordinaryBase_iff (rawOfExpArith M)).mpr
  rw [ordinaryStructure_rawOfExpArith]
  exact OrdinaryArithmetic.reduct_modelsISigma hI

end Pigeonhole_Principle.RawOrdinaryArithmetic

namespace Pigeonhole_Principle.OrdinaryRelative

open FirstOrderProof

universe u

theorem modelsOrdinaryArithmeticTheory {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) : FirstOrderProof.ModelsTheory OrdinaryArithmeticTheory M := by
  intro φ hφ
  exact (RawOrdinaryArithmetic.rawOfExpArith_holds φ Fin.elim0 Fin.elim0).mp
    (RawOrdinaryArithmetic.rawOfExpArith_modelsOrdinaryBase hI φ hφ)

theorem modelsOrdinaryRCA0Theory_iff_rca0 {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (𝒮 : Set (Set M)) :
    SecondOrderProof.ModelsTheory OrdinaryRCA0Theory M 𝒮 ↔ ModelsRCA0 M 𝒮 := by
  rw [modelsOrdinaryRCA0Theory_iff, modelsOrdinaryRCA0_iff hI]
  exact and_iff_right (modelsOrdinaryArithmeticTheory hI)

end Pigeonhole_Principle.OrdinaryRelative
