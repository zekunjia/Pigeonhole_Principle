module

public import Pigeonhole_Principle.RawArithmeticModels
public import Pigeonhole_Principle.OrdinaryArithmeticTranslation
public import Pigeonhole_Principle.OrdinaryArithmeticExpansion

@[expose] public section

namespace Pigeonhole_Principle.RawOrdinaryArithmetic

open FFL FirstOrder
open Pigeonhole_Principle.FirstOrderProof

universe u

@[instance_reducible] def ordinaryStructure {M : Type u} (A : RawArithmetic M) : ORingStructure M where
  zero := A.zero
  one := A.one
  add := A.add
  mul := A.mul
  lt x y := ¬ A.le y x

def translateFormula {ξ : Type*} {n : ℕ} :
    ArithmeticSemiformula ξ n → ∀ {q : ℕ}, (ξ → L2Term q) → (Fin n → L2Term q) → FOFormula q
  | .verum, _, _, _ => .top
  | .falsum, _, _, _ => .falsum
  | .rel Language.ORing.Rel.eq ts, _, ρ, σ =>
      .eq (OrdinaryArithmetic.translateTerm ρ σ (ts 0)) (OrdinaryArithmetic.translateTerm ρ σ (ts 1))
  | .rel Language.ORing.Rel.lt ts, _, ρ, σ =>
      .lt (OrdinaryArithmetic.translateTerm ρ σ (ts 0)) (OrdinaryArithmetic.translateTerm ρ σ (ts 1))
  | .nrel Language.ORing.Rel.eq ts, _, ρ, σ =>
      (L2Formula.eq (OrdinaryArithmetic.translateTerm ρ σ (ts 0))
        (OrdinaryArithmetic.translateTerm ρ σ (ts 1))).not
  | .nrel Language.ORing.Rel.lt ts, _, ρ, σ =>
      (L2Formula.lt (OrdinaryArithmetic.translateTerm ρ σ (ts 0))
        (OrdinaryArithmetic.translateTerm ρ σ (ts 1))).not
  | .and φ ψ, _, ρ, σ => (translateFormula φ ρ σ).and (translateFormula ψ ρ σ)
  | .or φ ψ, _, ρ, σ => (translateFormula φ ρ σ).or (translateFormula ψ ρ σ)
  | .all φ, _, ρ, σ => (translateFormula φ (fun i ↦ (ρ i).lift) (OrdinaryArithmetic.liftBounds σ)).all
  | .exs φ, _, ρ, σ => (translateFormula φ (fun i ↦ (ρ i).lift) (OrdinaryArithmetic.liftBounds σ)).ex

def translateSentence (φ : ArithmeticSentence) : FOFormula 0 :=
  translateFormula φ Empty.elim Fin.elim0

section RawSemantics

variable {M : Type u} (A : RawArithmetic M)

theorem evalTerm_renameVars {m n : ℕ} (ρ : Fin m → Fin n) (t : L2Term m) (v : Fin n → M) :
    A.evalTerm v (t.rename ρ) = A.evalTerm (v ∘ ρ) t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t s iht ihs => exact congrArg₂ A.add iht ihs
  | mul t s iht ihs => exact congrArg₂ A.mul iht ihs
  | exp2 t iht => exact congrArg A.exp2 iht

@[simp] theorem evalTerm_lift {m : ℕ} (t : L2Term m) (v : Fin m → M) (x : M) :
    A.evalTerm (Fin.snoc v x) t.lift = A.evalTerm v t := by
  rw [L2Term.lift, evalTerm_renameVars]
  congr 1
  funext i
  simp

theorem eval_translateTerm {ξ : Type*} {n q : ℕ} (ρ : ξ → L2Term q)
    (σ : Fin n → L2Term q) (t : ArithmeticSemiterm ξ n) (v : Fin q → M) :
    letI := ordinaryStructure A
    A.evalTerm v (OrdinaryArithmetic.translateTerm ρ σ t) =
      t.val (fun i ↦ A.evalTerm v (σ i)) (fun x ↦ A.evalTerm v (ρ x)) := by
  let _ := ordinaryStructure A
  induction t with
  | bvar i => rfl
  | fvar i => rfl
  | func f ts ih =>
      cases f
      · rfl
      · rfl
      · exact congrArg₂ A.add (ih 0) (ih 1)
      · exact congrArg₂ A.mul (ih 0) (ih 1)

theorem eval_liftBounds {n q : ℕ} (σ : Fin n → L2Term q) (v : Fin q → M) (x : M) :
    (fun i ↦ A.evalTerm (Fin.snoc v x) (OrdinaryArithmetic.liftBounds σ i)) =
      Matrix.vecCons x (fun i ↦ A.evalTerm v (σ i)) := by
  funext i
  cases i using Fin.cases <;> simp [OrdinaryArithmetic.liftBounds, RawArithmetic.evalTerm]

theorem holds_translateFormula {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    letI := ordinaryStructure A
    ∀ {q : ℕ} (ρ : ξ → L2Term q) (σ : Fin n → L2Term q) (v : Fin q → M),
      A.Holds (translateFormula φ ρ σ) v ↔
        φ.Eval (fun i ↦ A.evalTerm v (σ i)) (fun x ↦ A.evalTerm v (ρ x)) := by
  let _ := ordinaryStructure A
  induction φ with
  | verum => intro q ρ σ v; change (False → False) ↔ True; simp
  | falsum => intro q ρ σ v; rfl
  | rel f ts =>
      intro q ρ σ v
      cases f
      · simp only [translateFormula, RawArithmetic.Holds, RawArithmetic.HoldsWith,
          eval_translateTerm, Semiformula.eval_rel]
        rfl
      · simp only [translateFormula, L2Formula.lt, L2Formula.not, RawArithmetic.Holds,
          RawArithmetic.HoldsWith, eval_translateTerm, Semiformula.eval_rel]
        rfl
  | nrel f ts =>
      intro q ρ σ v
      cases f
      · simp only [translateFormula, RawArithmetic.holds_not, RawArithmetic.Holds,
          RawArithmetic.HoldsWith, eval_translateTerm, Semiformula.eval_nrel]
        rfl
      · simp only [translateFormula, L2Formula.lt, L2Formula.not,
          RawArithmetic.Holds, RawArithmetic.HoldsWith, eval_translateTerm,
          Semiformula.eval_nrel]
        rfl
  | and φ ψ ihφ ihψ =>
      intro q ρ σ v
      rw [translateFormula, RawArithmetic.holds_and]
      exact and_congr (ihφ ρ σ v) (ihψ ρ σ v)
  | or φ ψ ihφ ihψ =>
      intro q ρ σ v
      rw [translateFormula, RawArithmetic.holds_or]
      exact or_congr (ihφ ρ σ v) (ihψ ρ σ v)
  | all φ ih =>
      intro q ρ σ v
      change (∀ x : M, A.Holds (translateFormula φ (fun i ↦ (ρ i).lift)
        (OrdinaryArithmetic.liftBounds σ)) (Fin.snoc v x)) ↔
        ∀ x : M, φ.Eval (Matrix.vecCons x (fun i ↦ A.evalTerm v (σ i)))
          (fun i ↦ A.evalTerm v (ρ i))
      apply forall_congr'
      intro x
      simpa only [eval_liftBounds, evalTerm_lift] using
        ih (fun i ↦ (ρ i).lift) (OrdinaryArithmetic.liftBounds σ) (Fin.snoc v x)
  | exs φ ih =>
      intro q ρ σ v
      rw [translateFormula, RawArithmetic.holds_ex]
      change (∃ x : M, A.Holds (translateFormula φ (fun i ↦ (ρ i).lift)
        (OrdinaryArithmetic.liftBounds σ)) (Fin.snoc v x)) ↔
        ∃ x : M, φ.Eval (Matrix.vecCons x (fun i ↦ A.evalTerm v (σ i)))
          (fun i ↦ A.evalTerm v (ρ i))
      apply exists_congr
      intro x
      simpa only [eval_liftBounds, evalTerm_lift] using
        ih (fun i ↦ (ρ i).lift) (OrdinaryArithmetic.liftBounds σ) (Fin.snoc v x)

theorem holds_translateSentence (φ : ArithmeticSentence) :
    letI := ordinaryStructure A
    A.Holds (translateSentence φ) Fin.elim0 ↔ M↓[ℒₒᵣ] ⊧ φ := by
  let _ := ordinaryStructure A
  have he : (fun x : Empty ↦ A.evalTerm (Fin.elim0 : Fin 0 → M) (Empty.elim x)) = Empty.elim := by
    funext x
    exact x.elim
  have h := holds_translateFormula A φ (q := 0) Empty.elim Fin.elim0 Fin.elim0
  rw [he] at h
  simpa only [translateSentence, models_iff, Semiformula.Realize, Matrix.empty_eq] using h

end RawSemantics

end Pigeonhole_Principle.RawOrdinaryArithmetic

namespace Pigeonhole_Principle.OrdinaryRelative

open FFL FirstOrder

def OrdinaryArithmeticTheory : FirstOrderProof.Theory :=
  RawOrdinaryArithmetic.translateSentence '' Arithmetic.ISigma 1

end Pigeonhole_Principle.OrdinaryRelative

namespace Pigeonhole_Principle.RawOrdinaryArithmetic

open FFL FirstOrder
open Pigeonhole_Principle.FirstOrderProof

universe u

variable {M : Type u} (A : RawArithmetic M)

theorem models_ordinaryBase_iff :
    A.Models OrdinaryRelative.OrdinaryArithmeticTheory ↔
      letI := ordinaryStructure A
      M↓[ℒₒᵣ] ⊧* Arithmetic.ISigma 1 := by
  let _ := ordinaryStructure A
  constructor
  · intro h
    apply Semantics.modelsSet_iff.mpr
    intro φ hφ
    exact (holds_translateSentence A φ).mp (h _ ⟨φ, hφ, rfl⟩)
  · intro h φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    exact (holds_translateSentence A ψ).mpr (h.models_set hψ)

@[instance_reducible] noncomputable def expansion
    (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) : ExpArith M := by
  letI := ordinaryStructure A
  letI : M↓[ℒₒᵣ] ⊧* Arithmetic.ISigma 1 := (models_ordinaryBase_iff A).mp h
  exact OrdinaryArithmetic.expansion M

theorem expansion_modelsISigma (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) :
    letI := expansion A h
    ModelsFirstOrderISigma 1 M := by
  let _ := ordinaryStructure A
  let _ : M↓[ℒₒᵣ] ⊧* Arithmetic.ISigma 1 := (models_ordinaryBase_iff A).mp h
  intro m φ hφ v h0 hs x
  exact OrdinaryArithmetic.expansion_modelsISigma (M := M) (n := 1) le_rfl φ hφ v h0 hs x

theorem expansion_zero (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) :
    letI := expansion A h
    (0 : M) = A.zero := rfl

theorem expansion_one (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) :
    letI := expansion A h
    (1 : M) = A.one := rfl

theorem expansion_add (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) (x y : M) :
    letI := expansion A h
    x + y = A.add x y := rfl

theorem expansion_mul (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) (x y : M) :
    letI := expansion A h
    x * y = A.mul x y := rfl

theorem expansion_lt_iff (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) (x y : M) :
    letI := expansion A h
    x < y ↔ ¬ A.le y x := Iff.rfl

theorem expansion_le_iff (h : A.Models OrdinaryRelative.OrdinaryArithmeticTheory) (x y : M) :
    letI := expansion A h
    x ≤ y ↔ A.le x y := by
  let _ := expansion A h
  exact ((not_lt (a := y) (b := x)).symm.trans (not_congr (expansion_lt_iff A h y x))).trans not_not

end Pigeonhole_Principle.RawOrdinaryArithmetic
