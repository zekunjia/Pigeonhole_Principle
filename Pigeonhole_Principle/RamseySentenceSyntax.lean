module

public import Pigeonhole_Principle.FirstOrderSentenceSyntax
public import Pigeonhole_Principle.RamseyArityLifting

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

namespace SentenceFunctions

def rename {r p : ℕ} (F : UniformBoundedFunction.{u} r) (ρ : Fin r → Fin p) :
    UniformBoundedFunction.{u} p := F.comp (fun i ↦ UniformBoundedFunction.var (ρ i))

def lift {r : ℕ} (F : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} (r + 1) :=
  rename F Fin.castSucc

def append {r : ℕ} (F : UniformBoundedFunction.{u} r) (k : ℕ) :
    UniformBoundedFunction.{u} (r + k) := rename F (Fin.castAdd k)

@[simp] theorem eval_lift {M : Type u} [ExpArith M] {r : ℕ}
    (F : UniformBoundedFunction.{u} r) (v : Fin r → M) (x : M) :
    (lift F).eval (Fin.snoc v x) = F.eval v := by
  simp only [lift, rename, UniformBoundedFunction.eval_comp,
    UniformBoundedFunction.eval_var, Fin.snoc_castSucc]

@[simp] theorem eval_append {M : Type u} [ExpArith M] {r k : ℕ}
    (F : UniformBoundedFunction.{u} r) (v : Fin r → M) (w : Fin k → M) :
    (append F k).eval (Fin.append v w) = F.eval v := by
  change F.eval (fun i ↦ Fin.append v w (Fin.castAdd k i)) = F.eval v
  congr 1
  funext i
  exact Fin.append_left v w i

end SentenceFunctions

namespace UniformFormula

def less {q : ℕ} (F G : UniformBoundedFunction.{u} q) : UniformFormula.{u} q :=
  of_bounded (UniformBoundedPredicate.lt F G)

@[simp] theorem eval_less {M : Type u} [ExpArith M] {q : ℕ}
    (F G : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (less F G).eval v ↔ F.eval v < G.eval v := not_le

def atFormula {p r q : ℕ} (θ : FOFormula (p + r + 1))
    (V : Fin p → UniformBoundedFunction.{u} q)
    (X : Fin r → UniformBoundedFunction.{u} q) (I : UniformBoundedFunction.{u} q) :
    UniformFormula.{u} q := (of_formula θ).comp (Fin.snoc (Fin.append V X) I)

@[simp] theorem eval_atFormula {M : Type u} [ExpArith M] {p r q : ℕ}
    (θ : FOFormula (p + r + 1)) (V : Fin p → UniformBoundedFunction.{u} q)
    (X : Fin r → UniformBoundedFunction.{u} q) (I : UniformBoundedFunction.{u} q)
    (v : Fin q → M) :
    (atFormula θ V X I).eval v ↔
      FOHolds θ (Fin.snoc (Fin.append (fun i ↦ (V i).eval v) (fun i ↦ (X i).eval v)) (I.eval v)) := by
  change FOHolds θ (fun i ↦ ((Fin.snoc (Fin.append V X) I :
    Fin (p + r + 1) → UniformBoundedFunction.{u} q) i).eval v) ↔ _
  have henv : (fun i ↦ ((Fin.snoc (Fin.append V X) I :
      Fin (p + r + 1) → UniformBoundedFunction.{u} q) i).eval v) =
      Fin.snoc (Fin.append (fun i ↦ (V i).eval v) (fun i ↦ (X i).eval v)) (I.eval v) := by
    ext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast i =>
        simp only [Fin.snoc_castSucc]
        cases i using Fin.addCases <;> simp
  rw [henv]

def increasing {r q : ℕ} (X : Fin r → UniformBoundedFunction.{u} q) : UniformFormula.{u} q :=
  allFin fun i ↦ allFin fun j ↦ if i < j then less (X i) (X j) else of_formula .top

@[simp] theorem eval_increasing {M : Type u} [ExpArith M] {r q : ℕ}
    (X : Fin r → UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (increasing X).eval v ↔ StrictMono (fun i ↦ (X i).eval v) := by
  change (∀ i j, (if i < j then less (X i) (X j) else of_formula .top).eval v) ↔ _
  constructor
  · intro h i j hij
    simpa only [ite_eq_left hij, eval_less] using h i j
  · intro h i j
    by_cases hij : i < j
    · simpa only [ite_eq_left hij, eval_less] using h hij
    · simp only [ite_eq_right hij, of_formula, FOHolds, L2Formula.holds_top]

end UniformFormula

namespace RamseySentences

open SentenceFunctions UniformFormula

noncomputable def coloring {p r q : ℕ} (θ : FOFormula (p + r + 1))
    (V : Fin p → UniformBoundedFunction.{u} q) (B K : UniformBoundedFunction.{u} q) :
    UniformFormula.{u} q :=
  let V' := fun i ↦ append (V i) r
  let X := fun i : Fin r ↦ UniformBoundedFunction.var (Fin.natAdd q i)
  let I := UniformBoundedFunction.var (Fin.last (q + r))
  let body := (less I (lift (append K r))).and
    (atFormula θ (fun i ↦ lift (V' i)) (fun i ↦ lift (X i)) I)
  ((increasing X).imp ((allFin fun i ↦ less (X i) (append B r)).imp body.exUnique)).allTuple

theorem eval_coloring {M : Type u} [ExpArith M] {p r q : ℕ}
    (θ : FOFormula (p + r + 1)) (V : Fin p → UniformBoundedFunction.{u} q)
    (B K : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (coloring θ V B K).eval v ↔ FormulaColoring θ (fun i ↦ (V i).eval v) (B.eval v) (K.eval v) := by
  simp only [coloring, eval_allTuple, eval_imp, eval_increasing, eval_allFin, eval_less,
    eval_exUnique, eval_and, eval_atFormula, eval_lift, eval_append,
    UniformBoundedFunction.eval_var, Fin.snoc_last, Fin.append_right]
  rfl

noncomputable def homogeneous {p r q : ℕ} (θ : FOFormula (p + r + 1))
    (V : Fin p → UniformBoundedFunction.{u} q)
    (A B C I : UniformBoundedFunction.{u} q) : UniformFormula.{u} q :=
  let J₁ := UniformBoundedFunction.var (Fin.last q)
  let entries := ((less J₁ (lift A)).imp
    (less (UniformBoundedFunction.seq (lift B) (lift C) J₁) (lift B))).all
  let J₂ := UniformBoundedFunction.var (Fin.last q).castSucc
  let L₂ := UniformBoundedFunction.var (Fin.last (q + 1))
  let ordered := ((less J₂ L₂).imp ((less L₂ (lift (lift A))).imp
    (less (UniformBoundedFunction.seq (lift (lift B)) (lift (lift C)) J₂)
      (UniformBoundedFunction.seq (lift (lift B)) (lift (lift C)) L₂)))).all.all
  let X := fun j : Fin r ↦ UniformBoundedFunction.var (Fin.natAdd q j)
  let tuples := ((increasing X).imp
    ((allFin fun j ↦ less (X j) (append A r)).imp
      (atFormula θ (fun j ↦ append (V j) r)
        (fun j ↦ UniformBoundedFunction.seq (append B r) (append C r) (X j))
        (append I r)))).allTuple
  (less C (B.mul A).exp2).and (entries.and (ordered.and tuples))

theorem eval_homogeneous {M : Type u} [ExpArith M] {p r q : ℕ}
    (θ : FOFormula (p + r + 1)) (V : Fin p → UniformBoundedFunction.{u} q)
    (A B C I : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (homogeneous θ V A B C I).eval v ↔
      FormulaHomogeneousSequence θ (fun j ↦ (V j).eval v)
        (A.eval v) (B.eval v) (C.eval v) (I.eval v) := by
  simp only [homogeneous, eval_and, eval_less, eval_all, eval_imp, eval_allTuple,
    eval_increasing, eval_allFin, eval_atFormula, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_seq, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_mul, eval_lift, eval_append, Fin.snoc_last,
    Fin.snoc_castSucc, Fin.append_right]
  rfl

noncomputable def forColor {p r : ℕ} (θ : FOFormula (p + r + 1)) : UniformFormula.{u} 1 :=
  let V := fun j : Fin p ↦ UniformBoundedFunction.var (Fin.natAdd 3 j)
  let K := UniformBoundedFunction.var (Fin.castAdd p (0 : Fin 3))
  let A := UniformBoundedFunction.var (Fin.castAdd p (1 : Fin 3))
  let B := UniformBoundedFunction.var (Fin.castAdd p (2 : Fin 3))
  let C := UniformBoundedFunction.var (Fin.last (3 + p)).castSucc
  let I := UniformBoundedFunction.var (Fin.last (3 + p + 1))
  let conclusion := ((less I (lift (lift K))).and
    (homogeneous θ (fun j ↦ lift (lift (V j))) (lift (lift A)) (lift (lift B)) C I)).ex.ex
  ((coloring θ V B K).imp conclusion).allTuple.ex.all

theorem eval_forColor {M : Type u} [ExpArith M] {p r : ℕ}
    (θ : FOFormula (p + r + 1)) (v : Fin 1 → M) :
    (forColor θ).eval v ↔ ∀ a : M, ∃ b : M, ∀ w : Fin p → M,
      FormulaColoring θ w b (v 0) →
        ∃ c : M, ∃ i < v 0, FormulaHomogeneousSequence θ w a b c i := by
  simp only [forColor, eval_all, eval_ex, eval_allTuple, eval_imp, eval_coloring,
    eval_and, eval_less, eval_homogeneous, eval_lift, UniformBoundedFunction.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
  rfl

noncomputable def sentence {p r : ℕ} (θ : FOFormula (p + r + 1)) : FOFormula 0 :=
  ((less (UniformBoundedFunction.const 0) (UniformBoundedFunction.var (0 : Fin 1))).imp
    (forColor.{u} θ)).all.formula

noncomputable def fixedColorSentence {p r : ℕ} (θ : FOFormula (p + r + 1)) (k : ℕ) : FOFormula 0 :=
  ((forColor.{u} θ).comp ![UniformBoundedFunction.const k]).formula

theorem holds_sentence {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    {p r : ℕ} (θ : FOFormula (p + r + 1)) :
    FOHolds (sentence.{u} θ) (Fin.elim0 : Fin 0 → M) ↔
      ∀ k : M, 0 < k → ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
        FormulaColoring θ v b k →
          ∃ c : M, ∃ i < k, FormulaHomogeneousSequence θ v a b c i := by
  unfold sentence
  rw [UniformFormula.holds_iff _ hI0]
  simp only [eval_all, eval_imp, eval_less, UniformBoundedFunction.eval_const,
    UniformBoundedFunction.eval_var, eval_forColor, Nat.cast_zero]
  rfl

theorem holds_fixedColorSentence {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    {p r : ℕ} (θ : FOFormula (p + r + 1)) (k : ℕ) :
    FOHolds (fixedColorSentence.{u} θ k) (Fin.elim0 : Fin 0 → M) ↔
      ∀ a : M, ∃ b : M, ∀ v : Fin p → M,
        FormulaColoring θ v b (k : M) →
          ∃ c : M, ∃ i < (k : M), FormulaHomogeneousSequence θ v a b c i := by
  unfold fixedColorSentence
  rw [UniformFormula.holds_iff _ hI0]
  simp only [eval_comp, eval_forColor, Matrix.cons_val_zero, UniformBoundedFunction.eval_const]

end RamseySentences
end Pigeonhole_Principle.FirstOrderProof
