module

public import Pigeonhole_Principle.FullArithmeticDefinability
public import PaperLib.ModelTheory.Arithmetic.PeanoTheory

@[expose] public section

namespace Pigeonhole_Principle.PaperLibPA

open FirstOrder Language
open FirstOrder.Arithmetic

variable {n : ℕ}

def term : Language.arithmetic.Term (Empty ⊕ Fin n) → L2Term n
  | .var (.inl e) => e.elim
  | .var (.inr i) => .var i
  | .func (.inl .zero) _ => .zero
  | .func (.inl .one) _ => .one
  | .func (.inl .add) v => .add (term (v 0)) (term (v 1))
  | .func (.inl .mul) v => .mul (term (v 0)) (term (v 1))
  | .func (.inr e) _ => e.elim

def formula : {k : ℕ} → Language.arithmetic.BoundedFormula Empty k → FOFormula k
  | _, .falsum => .falsum
  | _, .equal t s => .eq (term t) (term s)
  | _, .rel (.inl e) _ => e.elim
  | _, .rel (.inr .le) a => .le (term (a 0)) (term (a 1))
  | _, .imp φ ψ => .imp (formula φ) (formula ψ)
  | _, .all φ => .all (formula φ)

variable {M : Type*} [ExpArith M]

local instance : CompatibleArithmetic M := compatibleArithmeticOf M

theorem term_correct (t : Language.arithmetic.Term (Empty ⊕ Fin n))
    (v : Fin n → M) (u : Empty → M) :
    t.realize (Sum.elim u v) = (term t).eval v := by
  induction t with
  | var i => cases i with
    | inl e => exact e.elim
    | inr i => rfl
  | func f a ih =>
    cases f with
    | inr e => exact e.elim
    | inl f =>
      cases f with
      | zero => rfl
      | one => rfl
      | add => exact congrArg₂ (· + ·) (ih 0) (ih 1)
      | mul => exact congrArg₂ (· * ·) (ih 0) (ih 1)

theorem formula_correct (φ : Language.arithmetic.BoundedFormula Empty n)
    (v : Fin n → M) (u : Empty → M) :
    φ.Realize u v ↔ FOHolds (formula φ) v := by
  induction φ with
  | falsum => rfl
  | equal t s =>
    exact iff_of_eq (congrArg₂ Eq (term_correct t v u) (term_correct s v u))
  | rel r a =>
    cases r with
    | inl e => exact e.elim
    | inr r =>
      cases r with
      | le => exact iff_of_eq (congrArg₂ (· ≤ ·) (term_correct (a 0) v u) (term_correct (a 1) v u))
  | imp φ ψ hφ hψ => exact imp_congr (hφ v) (hψ v)
  | all φ ih => exact forall_congr' fun x => ih (Fin.snoc v x)

theorem models_peanoTheory (hPA : ModelsFirstOrderPA M) : M ⊨ peanoTheory := by
  rw [peanoTheory_def, Theory.model_union_iff]
  refine ⟨models_paMinusTheory_of_discreteOrderedSemiring M, (Theory.model_iff _).mpr ?_⟩
  rintro _ ⟨k, φ, rfl⟩
  rw [realize_inductionSentence]
  intro v ⟨hz, hs⟩ x
  apply (formula_correct φ _ default).mpr
  apply hPA (formula φ) v ((formula_correct φ _ default).mp hz)
  intro a ha
  exact (formula_correct φ _ default).mp (hs a ((formula_correct φ _ default).mpr ha))

end Pigeonhole_Principle.PaperLibPA
