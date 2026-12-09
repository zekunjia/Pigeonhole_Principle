module

public import Pigeonhole_Principle.UniformBoundedConditional

@[expose] public section

namespace Pigeonhole_Principle.UniformBoundedFunction

universe u

noncomputable def finiteSelect {p : ℕ} : {r : ℕ} →
    (Fin r → UniformBoundedPredicate.{u} p) →
    (Fin r → UniformBoundedFunction.{u} p) → UniformBoundedFunction.{u} p →
      UniformBoundedFunction.{u} p
  | 0, _, _, fallback => fallback
  | r + 1, P, F, fallback => .ite (P 0) (F 0)
      (finiteSelect (fun i : Fin r ↦ P i.succ) (fun i : Fin r ↦ F i.succ) fallback)

variable {M : Type u} [ExpArith M] {p r : ℕ}

theorem eval_finiteSelect_none (P : Fin r → UniformBoundedPredicate.{u} p)
    (F : Fin r → UniformBoundedFunction.{u} p) (fallback : UniformBoundedFunction.{u} p)
    (v : Fin p → M) (h : ∀ i, ¬(P i).eval v) :
    (finiteSelect P F fallback).eval v = fallback.eval v := by
  classical
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [finiteSelect, eval_ite, h 0, ite_false]
      exact ih _ _ (fun i ↦ h i.succ)

theorem eval_finiteSelect_eq (P : Fin r → UniformBoundedPredicate.{u} p)
    (F : Fin r → UniformBoundedFunction.{u} p) (fallback : UniformBoundedFunction.{u} p)
    (v : Fin p → M) (i : Fin r) (hi : (P i).eval v)
    (hother : ∀ j, j ≠ i → ¬(P j).eval v) :
    (finiteSelect P F fallback).eval v = (F i).eval v := by
  classical
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
      cases i using Fin.cases with
      | zero => simp only [finiteSelect, eval_ite, hi, ite_true]
      | succ i =>
          have hzero : ¬(P 0).eval v := hother 0 (Fin.succ_ne_zero i).symm
          simp only [finiteSelect, eval_ite, hzero, ite_false]
          exact ih _ _ i hi (fun j hj ↦ hother j.succ (fun he ↦ hj (Fin.succ_injective _ he)))

noncomputable def selectIndex (A : UniformBoundedFunction.{u} p)
    (F : Fin r → UniformBoundedFunction.{u} p) (fallback : UniformBoundedFunction.{u} p) :
    UniformBoundedFunction.{u} p :=
  finiteSelect (fun i ↦ .eq A (.const i.val)) F fallback

theorem eval_selectIndex_eq (A : UniformBoundedFunction.{u} p)
    (F : Fin r → UniformBoundedFunction.{u} p) (fallback : UniformBoundedFunction.{u} p)
    (v : Fin p → M) (i : Fin r) (hi : A.eval v = (i.val : M)) :
    (selectIndex A F fallback).eval v = (F i).eval v := by
  classical
  apply eval_finiteSelect_eq _ _ _ v i
    (by simpa only [UniformBoundedPredicate.eval_eq, eval_const] using hi)
  intro j hji hj
  simp only [UniformBoundedPredicate.eval_eq, eval_const] at hj
  exact hji (Fin.ext (Nat.cast_injective (hj.symm.trans hi)))

theorem eval_selectIndex_none (A : UniformBoundedFunction.{u} p)
    (F : Fin r → UniformBoundedFunction.{u} p) (fallback : UniformBoundedFunction.{u} p)
    (v : Fin p → M) (h : ∀ i : Fin r, A.eval v ≠ (i.val : M)) :
    (selectIndex A F fallback).eval v = fallback.eval v := by
  apply eval_finiteSelect_none _ _ _ v
  intro i
  simpa only [UniformBoundedPredicate.eval_eq, eval_const] using h i

end Pigeonhole_Principle.UniformBoundedFunction
