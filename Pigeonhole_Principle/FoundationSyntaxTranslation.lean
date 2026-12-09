module

public import Pigeonhole_Principle.RawArithmeticModels
public import Foundation.FirstOrder.Tarski.Eq

@[expose] public section

namespace Pigeonhole_Principle.FoundationBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof

universe u

inductive FunctionSymbol : ℕ → Type
  | zero : FunctionSymbol 0
  | one : FunctionSymbol 0
  | add : FunctionSymbol 2
  | mul : FunctionSymbol 2
  | exp2 : FunctionSymbol 1

inductive RelationSymbol : ℕ → Type
  | equal : RelationSymbol 2
  | le : RelationSymbol 2

abbrev language : Language := ⟨FunctionSymbol, RelationSymbol⟩

instance languageEq : Language.Eq language := ⟨RelationSymbol.equal⟩

def translateTerm {m : ℕ} : L2Term m → ClosedSemiterm language m
  | .var i => .bvar i.rev
  | .zero => .func FunctionSymbol.zero ![]
  | .one => .func FunctionSymbol.one ![]
  | .add t s => .func FunctionSymbol.add ![translateTerm t, translateTerm s]
  | .mul t s => .func FunctionSymbol.mul ![translateTerm t, translateTerm s]
  | .exp2 t => .func FunctionSymbol.exp2 ![translateTerm t]

def translateAux {m k : ℕ} : L2Formula m k → Semisentence language m
  | .falsum => .falsum
  | .eq t s => .rel RelationSymbol.equal ![translateTerm t, translateTerm s]
  | .le t s => .rel RelationSymbol.le ![translateTerm t, translateTerm s]
  | .mem _ _ => .falsum
  | .imp φ ψ => translateAux φ 🡒 translateAux ψ
  | .all φ => .all (translateAux φ)

def translateFormula {m : ℕ} (φ : FOFormula m) : Semisentence language m := translateAux φ

@[instance_reducible] def interpretation {M : Type u} (A : RawArithmetic M) :
    Tarski.Structure language M where
  func
    | _, .zero, _ => A.zero
    | _, .one, _ => A.one
    | _, .add, v => A.add (v 0) (v 1)
    | _, .mul, v => A.mul (v 0) (v 1)
    | _, .exp2, v => A.exp2 (v 0)
  rel
    | _, .equal, v => v 0 = v 1
    | _, .le, v => A.le (v 0) (v 1)

def rawStructure (M : Type u) [S : Tarski.Structure language M] : RawArithmetic M where
  zero := S.func FunctionSymbol.zero ![]
  one := S.func FunctionSymbol.one ![]
  add x y := S.func FunctionSymbol.add ![x, y]
  mul x y := S.func FunctionSymbol.mul ![x, y]
  exp2 x := S.func FunctionSymbol.exp2 ![x]
  le x y := S.rel RelationSymbol.le ![x, y]

theorem val_translateTerm {M : Type u} [Tarski.Structure language M]
    {m : ℕ} (t : L2Term m) (v : Fin m → M) :
    (translateTerm t).val (v ∘ Fin.rev) Empty.elim = (rawStructure M).evalTerm v t := by
  induction t with
  | var i => simp [translateTerm, RawArithmetic.evalTerm]
  | zero => simp only [translateTerm, Semiterm.val_func, Matrix.comp₀, RawArithmetic.evalTerm, rawStructure]
  | one => simp only [translateTerm, Semiterm.val_func, Matrix.comp₀, RawArithmetic.evalTerm, rawStructure]
  | add t s iht ihs =>
      simp only [translateTerm, Semiterm.val_func, Matrix.comp₂,
        RawArithmetic.evalTerm, rawStructure, iht, ihs]
  | mul t s iht ihs =>
      simp only [translateTerm, Semiterm.val_func, Matrix.comp₂,
        RawArithmetic.evalTerm, rawStructure, iht, ihs]
  | exp2 t iht =>
      simp only [translateTerm, Semiterm.val_func, Matrix.comp₁,
        RawArithmetic.evalTerm, rawStructure, iht]

theorem eval_translateAux {M : Type u} [Tarski.Structure language M]
    [Tarski.Structure.Eq language M] {m k : ℕ} (φ : L2Formula m k) (hk : k = 0)
    (v : Fin m → M) (S : Fin k → Set M) :
    (translateAux φ).Eval (v ∘ Fin.rev) Empty.elim ↔ (rawStructure M).HoldsWith φ v S := by
  induction φ with
  | falsum => rfl
  | eq t s =>
      rw [translateAux, Semiformula.eval_rel, Matrix.comp₂]
      simp only [val_translateTerm, RawArithmetic.HoldsWith]
      exact Tarski.Structure.eq_lang (L := language)
  | le t s =>
      simp only [translateAux, Semiformula.eval_rel, Matrix.comp₂, val_translateTerm, RawArithmetic.HoldsWith, rawStructure]
  | mem j t => subst hk; exact Fin.elim0 j
  | imp φ ψ ihφ ihψ =>
      simp only [translateAux, LogicalConnective.HomClass.map_imply, RawArithmetic.HoldsWith, ihφ hk v S, ihψ hk v S, LogicalConnective.Prop.arrow_eq]
  | all φ ih =>
      rw [translateAux]
      change (∀ x : M, (translateAux φ).Eval (Matrix.vecCons x (v ∘ Fin.rev)) Empty.elim) ↔
        ∀ x : M, (rawStructure M).HoldsWith φ (Fin.snoc v x) S
      apply forall_congr'
      intro x
      have henv : Fin.snoc v x ∘ Fin.rev = Matrix.vecCons x (v ∘ Fin.rev) := by
        funext i
        cases i using Fin.cases <;> simp [Fin.rev_succ]
      rw [← henv]
      exact ih hk (Fin.snoc v x) S

theorem eval_translateFormula {M : Type u} [Tarski.Structure language M]
    [Tarski.Structure.Eq language M] {m : ℕ} (φ : FOFormula m) (v : Fin m → M) :
    (translateFormula φ).Eval (v ∘ Fin.rev) Empty.elim ↔ (rawStructure M).Holds φ v :=
  eval_translateAux φ rfl v Fin.elim0

theorem models_translateFormula {M : Type u} [Nonempty M] [Tarski.Structure language M]
    [Tarski.Structure.Eq language M] (φ : FOFormula 0) :
    M↓[language] ⊧ translateFormula φ ↔ (rawStructure M).Holds φ Fin.elim0 := by
  exact eval_translateFormula φ Fin.elim0

end Pigeonhole_Principle.FoundationBridge
