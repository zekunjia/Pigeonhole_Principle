module

public import Pigeonhole_Principle.DefinableLeastSkolem
public import Pigeonhole_Principle.SyntaxCountability
public import Mathlib.Data.W.Basic

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle.DefinableEndExtension

open ExpArith

universe u

inductive Symbol (M : Type u) where
  | constant (a : M)
  | diagonal
  | add
  | mul
  | sub
  | exp2
  | witness (m : ℕ) (φ : FOFormula (m + 1))
  deriving Countable

abbrev Symbol.arity {M : Type u} : Symbol M → ℕ
  | .constant _ => 0
  | .diagonal => 0
  | .add => 2
  | .mul => 2
  | .sub => 2
  | .exp2 => 1
  | .witness m _ => m

abbrev Representative (M : Type u) := WType (fun s : Symbol M ↦ Fin s.arity)

instance {M : Type u} [Countable M] : Countable (Representative M) := by
  let _ : Encodable (Symbol M) := Encodable.ofCountable (Symbol M)
  infer_instance

namespace Representative

variable {M : Type u} [ExpArith M]

def constant (a : M) : Representative M := WType.mk (.constant a) Fin.elim0
def diagonal : Representative M := WType.mk .diagonal Fin.elim0
def add (r s : Representative M) : Representative M := WType.mk .add ![r, s]
def mul (r s : Representative M) : Representative M := WType.mk .mul ![r, s]
def sub (r s : Representative M) : Representative M := WType.mk .sub ![r, s]
def exp2 (r : Representative M) : Representative M := WType.mk .exp2 ![r]
def witness {m : ℕ} (φ : FOFormula (m + 1)) (f : Fin m → Representative M) :
    Representative M := WType.mk (.witness m φ) f

def chooseWitness (hPA : ModelsFirstOrderPA M) {m : ℕ}
    (φ : FOFormula (m + 1)) (v : Fin m → M) : M := leastSkolem hPA φ v

theorem chooseWitness_spec (hPA : ModelsFirstOrderPA M) {m : ℕ}
    (φ : FOFormula (m + 1)) (v : Fin m → M)
    (h : ∃ z : M, FOHolds φ (Fin.snoc v z)) :
    FOHolds φ (Fin.snoc v (chooseWitness hPA φ v)) :=
  (leastSkolem_spec hPA φ v h).1

variable (hPA : ModelsFirstOrderPA M)

def operation (i : M) : (s : Symbol M) → (Fin s.arity → M) → M
  | .constant a, _ => a
  | .diagonal, _ => i
  | .add, f => f 0 + f 1
  | .mul, f => f 0 * f 1
  | .sub, f => subM (f 0) (f 1)
  | .exp2, f => ExpArith.exp2 (f 0)
  | .witness _ φ, f => chooseWitness hPA φ f

def eval (r : Representative M) (i : M) : M :=
  WType.elim M (fun s ↦ operation hPA i s.1 s.2) r

@[simp] theorem eval_constant (a i : M) : (constant a).eval hPA i = a := rfl
@[simp] theorem eval_diagonal (i : M) : (diagonal : Representative M).eval hPA i = i := rfl
@[simp] theorem eval_add (r s : Representative M) (i : M) :
    (add r s).eval hPA i = r.eval hPA i + s.eval hPA i := rfl
@[simp] theorem eval_mul (r s : Representative M) (i : M) :
    (mul r s).eval hPA i = r.eval hPA i * s.eval hPA i := rfl
@[simp] theorem eval_sub (r s : Representative M) (i : M) :
    (sub r s).eval hPA i = subM (r.eval hPA i) (s.eval hPA i) := rfl
@[simp] theorem eval_exp2 (r : Representative M) (i : M) :
    (exp2 r).eval hPA i = ExpArith.exp2 (r.eval hPA i) := rfl
@[simp] theorem eval_witness {m : ℕ} (φ : FOFormula (m + 1))
    (f : Fin m → Representative M) (i : M) :
    (witness φ f).eval hPA i = chooseWitness hPA φ (fun j ↦ (f j).eval hPA i) := rfl

theorem eval_witness_spec {m : ℕ} (φ : FOFormula (m + 1))
    (f : Fin m → Representative M) (i : M)
    (h : ∃ z : M, FOHolds φ (Fin.snoc (fun j ↦ (f j).eval hPA i) z)) :
    FOHolds φ (Fin.snoc (fun j ↦ (f j).eval hPA i) ((witness φ f).eval hPA i)) :=
  chooseWitness_spec hPA φ _ h

theorem eval_definable (r : Representative M) :
    FirstOrderFunction (fun v : Fin 1 → M ↦ r.eval hPA (v 0)) := by
  induction r with
  | mk s f ih =>
    cases s with
    | constant a => exact .const a
    | diagonal => exact .var 0
    | add => exact (ih 0).add (ih 1)
    | mul => exact (ih 0).mul (ih 1)
    | sub => exact (ih 0).subM (ih 1)
    | exp2 => exact (ih 0).exp2
    | witness m φ =>
      exact (leastSkolem_definable hPA φ).comp
        (fun j v ↦ eval hPA (f j) (v 0)) ih

end Representative

end Pigeonhole_Principle.DefinableEndExtension
