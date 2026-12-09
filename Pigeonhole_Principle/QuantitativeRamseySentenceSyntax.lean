module

public import Pigeonhole_Principle.RamseySentenceSyntax
public import Pigeonhole_Principle.ErdosRadoResults
public import Pigeonhole_Principle.BinomialPairResults

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace UniformBoundedFunction

noncomputable def powerM {q : ℕ} (B N : UniformBoundedFunction.{u} q) :
    UniformBoundedFunction.{u} q := powerFunction.comp ![B, N]

noncomputable def binomial {q : ℕ} (N K : UniformBoundedFunction.{u} q) :
    UniformBoundedFunction.{u} q := binomialFunction.comp ![N, K]

@[simp] theorem eval_powerM {M : Type u} [ExpArith M] {q : ℕ}
    (B N : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (B.powerM N).eval v = Pigeonhole_Principle.powerM (B.eval v) (N.eval v) := by
  change powerFunction.eval (fun i ↦ (![B, N] i).eval v) = powerFunction.eval ![B.eval v, N.eval v]
  apply congrArg powerFunction.eval
  ext i
  fin_cases i <;> rfl

@[simp] theorem eval_binomial {M : Type u} [ExpArith M] {q : ℕ}
    (N K : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (N.binomial K).eval v = binomialM (N.eval v) (K.eval v) := by
  change binomialFunction.eval (fun i ↦ (![N, K] i).eval v) =
    binomialFunction.eval ![N.eval v, K.eval v]
  apply congrArg binomialFunction.eval
  ext i
  fin_cases i <;> rfl

end UniformBoundedFunction

noncomputable def erdosRadoBoundFunction : ℕ → UniformBoundedFunction.{u} 2
  | 0 => .var 0
  | 1 => ((.var 1 : UniformBoundedFunction.{u} 2).mul ((UniformBoundedFunction.var 0).subM (.const 1))).add (.const 1)
  | r + 2 =>
      let Q := erdosRadoBoundFunction (r + 1)
      (Q.add (.const 1)).mul ((UniformBoundedFunction.var 1).powerM (Q.binomial (.const (r + 1))))

@[simp] theorem eval_erdosRadoBoundFunction {M : Type u} [ExpArith M]
    (r : ℕ) (v : Fin 2 → M) :
    (erdosRadoBoundFunction.{u} r).eval v = erdosRadoBound r (v 0) (v 1) := by
  cases r with
  | zero => rfl
  | succ r =>
      induction r with
      | zero => simp [erdosRadoBoundFunction, erdosRadoBound]
      | succ r ih =>
          simp only [erdosRadoBoundFunction, UniformBoundedFunction.eval_mul,
            UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_const,
            UniformBoundedFunction.eval_powerM, UniformBoundedFunction.eval_binomial,
            UniformBoundedFunction.eval_var, ih, Nat.cast_one, erdosRadoBound_step]

noncomputable def binomialPairBoundFunction : UniformBoundedFunction.{u} 2 :=
  (((.const 2 : UniformBoundedFunction.{u} 2).mul (.var 0)).subM (.const 2)).binomial
    ((UniformBoundedFunction.var 0).subM (.const 1))

@[simp] theorem eval_binomialPairBoundFunction {M : Type u} [ExpArith M]
    (v : Fin 2 → M) :
    binomialPairBoundFunction.{u}.eval v = binomialPairBound (v 0) := by
  simp only [binomialPairBoundFunction, UniformBoundedFunction.eval_binomial,
    UniformBoundedFunction.eval_subM, UniformBoundedFunction.eval_mul,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_var,
    Nat.cast_ofNat, Nat.cast_one, binomialPairBound]

namespace FirstOrderProof.RamseySentences

open SentenceFunctions UniformFormula

noncomputable def withBound {p r : ℕ} (θ : FOFormula (p + r + 1))
    (bound : UniformBoundedFunction.{u} 2) : UniformFormula.{u} 2 :=
  let V := fun j : Fin p ↦ UniformBoundedFunction.var (Fin.natAdd 2 j)
  let A := UniformBoundedFunction.var (Fin.castAdd p (0 : Fin 2))
  let K := UniformBoundedFunction.var (Fin.castAdd p (1 : Fin 2))
  let B := append bound p
  let C := UniformBoundedFunction.var (Fin.last (2 + p)).castSucc
  let I := UniformBoundedFunction.var (Fin.last (2 + p + 1))
  let conclusion := ((less I (lift (lift K))).and
    (homogeneous θ (fun j ↦ lift (lift (V j))) (lift (lift A)) (lift (lift B)) C I)).ex.ex
  ((coloring θ V B K).imp conclusion).allTuple

theorem eval_withBound {M : Type u} [ExpArith M] {p r : ℕ}
    (θ : FOFormula (p + r + 1)) (bound : UniformBoundedFunction.{u} 2)
    (v : Fin 2 → M) :
    (withBound θ bound).eval v ↔ ∀ w : Fin p → M,
      FormulaColoring θ w (bound.eval v) (v 1) →
        ∃ c : M, ∃ i < v 1,
          FormulaHomogeneousSequence θ w (v 0) (bound.eval v) c i := by
  simp only [withBound, eval_ex, eval_allTuple, eval_imp, eval_coloring,
    eval_and, eval_less, eval_homogeneous, eval_lift, eval_append,
    UniformBoundedFunction.eval_var, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.append_left, Fin.append_right]

noncomputable def boundSentence {p r : ℕ} (θ : FOFormula (p + r + 1))
    (bound : UniformBoundedFunction.{u} 2) : FOFormula 0 :=
  ((less (UniformBoundedFunction.const 0) (UniformBoundedFunction.var (1 : Fin 2))).imp
    (withBound θ bound)).all.all.formula

noncomputable def fixedBoundSentence {p r : ℕ} (θ : FOFormula (p + r + 1))
    (bound : UniformBoundedFunction.{u} 2) (k : ℕ) : FOFormula 0 :=
  ((withBound θ bound).comp ![UniformBoundedFunction.var 0, UniformBoundedFunction.const k]).all.formula

theorem holds_boundSentence {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    {p r : ℕ} (θ : FOFormula (p + r + 1)) (bound : UniformBoundedFunction.{u} 2) :
    FOHolds (boundSentence θ bound) (Fin.elim0 : Fin 0 → M) ↔
      ∀ a k : M, 0 < k → ∀ v : Fin p → M,
        FormulaColoring θ v (bound.eval ![a, k]) k →
          ∃ c : M, ∃ i < k, FormulaHomogeneousSequence θ v a (bound.eval ![a, k]) c i := by
  have henv (a k : M) : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) a) k = ![a, k] := by
    ext j
    fin_cases j <;> rfl
  unfold boundSentence
  rw [UniformFormula.holds_iff _ hI0]
  simp only [eval_all, eval_imp, eval_less, eval_withBound,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_var, Nat.cast_zero, henv,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem holds_fixedBoundSentence {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    {p r : ℕ} (θ : FOFormula (p + r + 1)) (bound : UniformBoundedFunction.{u} 2) (k : ℕ) :
    FOHolds (fixedBoundSentence θ bound k) (Fin.elim0 : Fin 0 → M) ↔
      ∀ a : M, ∀ v : Fin p → M,
        FormulaColoring θ v (bound.eval ![a, (k : M)]) (k : M) →
          ∃ c : M, ∃ i < (k : M),
            FormulaHomogeneousSequence θ v a (bound.eval ![a, (k : M)]) c i := by
  have henv (a : M) :
      (fun i : Fin 2 ↦ (![UniformBoundedFunction.var 0, UniformBoundedFunction.const k] i).eval
        (Fin.snoc (Fin.elim0 : Fin 0 → M) a)) = ![a, (k : M)] := by
    ext j
    fin_cases j
    · change Fin.snoc (α := fun _ ↦ M) (Fin.elim0 : Fin 0 → M) a (Fin.last 0) = a
      simp only [Fin.snoc_last]
    · simp
  unfold fixedBoundSentence
  rw [UniformFormula.holds_iff _ hI0]
  simp only [eval_all, eval_comp, eval_withBound, henv, Matrix.cons_val_zero, Matrix.cons_val_one]

end FirstOrderProof.RamseySentences
end Pigeonhole_Principle
