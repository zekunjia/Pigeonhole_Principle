module

public import Pigeonhole_Principle.OracleProgramFormula

@[expose] public section

namespace Pigeonhole_Principle.UniformOraclePredicate

universe u

variable {M : Type u} [ExpArith M] {p r : ℕ}

noncomputable def branch (P A B : UniformOraclePredicate.{u} p) : UniformOraclePredicate.{u} p :=
  (P.and A).or (P.not.and B)

open Classical in
@[simp] theorem eval_branch (P A B : UniformOraclePredicate.{u} p)
    (Z : Set M) (v : Fin p → M) :
    (branch P A B).eval Z v ↔ if P.eval Z v then A.eval Z v else B.eval Z v := by
  by_cases h : P.eval Z v <;> simp [branch, h]

noncomputable def selectIndex (A : UniformBoundedFunction.{u} p)
    (P : Fin r → UniformOraclePredicate.{u} p) (fallback : UniformOraclePredicate.{u} p) :
    UniformOraclePredicate.{u} p :=
  let isIndex := fun i : Fin r ↦ arithmetic (.eq A (.const i.val))
  (OracleProgram.finiteOr (fun i ↦ (isIndex i).and (P i))).or
    ((OracleProgram.finiteOr isIndex).not.and fallback)

theorem eval_selectIndex_eq (A : UniformBoundedFunction.{u} p)
    (P : Fin r → UniformOraclePredicate.{u} p) (fallback : UniformOraclePredicate.{u} p)
    (Z : Set M) (v : Fin p → M) (i : Fin r) (hi : A.eval v = (i.val : M)) :
    (selectIndex A P fallback).eval Z v ↔ (P i).eval Z v := by
  simp only [selectIndex, eval_or, eval_and, eval_not, OracleProgram.eval_finiteOr,
    eval_arithmetic, UniformBoundedPredicate.eval_eq, UniformBoundedFunction.eval_const]
  constructor
  · rintro (⟨j, hj, hP⟩ | ⟨hn, _⟩)
    · have hji : j = i := Fin.ext (Nat.cast_injective (hj.symm.trans hi))
      simpa only [hji] using hP
    · exact (hn ⟨i, hi⟩).elim
  · exact fun h ↦ Or.inl ⟨i, hi, h⟩

theorem eval_selectIndex_none (A : UniformBoundedFunction.{u} p)
    (P : Fin r → UniformOraclePredicate.{u} p) (fallback : UniformOraclePredicate.{u} p)
    (Z : Set M) (v : Fin p → M) (h : ∀ i : Fin r, A.eval v ≠ (i.val : M)) :
    (selectIndex A P fallback).eval Z v ↔ fallback.eval Z v := by
  simp only [selectIndex, eval_or, eval_and, eval_not, OracleProgram.eval_finiteOr,
    eval_arithmetic, UniformBoundedPredicate.eval_eq, UniformBoundedFunction.eval_const]
  constructor
  · rintro (⟨i, hi, _⟩ | ⟨_, hf⟩)
    · exact (h i hi).elim
    · exact hf
  · exact fun hf ↦ Or.inr ⟨fun ⟨i, hi⟩ ↦ h i hi, hf⟩

end Pigeonhole_Principle.UniformOraclePredicate
