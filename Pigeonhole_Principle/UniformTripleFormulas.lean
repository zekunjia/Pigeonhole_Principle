module

public import Pigeonhole_Principle.UniformBoundedVectors
public import Pigeonhole_Principle.UniformPairProductFormulas
public import Pigeonhole_Principle.CodedTripleCliques

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

namespace UniformBoundedFunction

noncomputable def tripleCode {r : ℕ} (X Y Z : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := X.pair (Y.pair Z)

noncomputable def tripleBound {r : ℕ} (D : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := (tripleCode D D D).add (.const 1)

@[simp] theorem eval_tripleCode {M : Type u} [ExpArith M] {r : ℕ}
    (X Y Z : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (tripleCode X Y Z).eval v = Pigeonhole_Principle.tripleCode (X.eval v) (Y.eval v) (Z.eval v) := rfl

@[simp] theorem eval_tripleBound {M : Type u} [ExpArith M] {r : ℕ}
    (D : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (tripleBound D).eval v = tripleIndexBound (D.eval v) := by
  simp [tripleBound, tripleIndexBound]

end UniformBoundedFunction

namespace TripleSyntax

noncomputable def cliqueBody : UniformBoundedPredicate.{u} 6 :=
  (UniformBoundedPredicate.lt (.var 3) (.var 4)).imp
    ((UniformBoundedPredicate.lt (.var 4) (.var 5)).imp
      ((UniformBoundedPredicate.eq (.bit (.var 2) (.var 3)) (.const 1)).imp
        ((UniformBoundedPredicate.eq (.bit (.var 2) (.var 4)) (.const 1)).imp
          ((UniformBoundedPredicate.eq (.bit (.var 2) (.var 5)) (.const 1)).imp
            (UniformBoundedPredicate.eq
              (.bit (.var 1) (.tripleCode (.var 3) (.var 4) (.var 5))) (.const 1))))))

noncomputable def isClique : UniformBoundedPredicate.{u} 3 :=
  ((cliqueBody.allBound (.var 0)).allBound (.var 0)).allBound (.var 0)

noncomputable def cliqueBound : UniformBoundedPredicate.{u} 3 :=
  ((isClique.comp ![.var 0, .var 1, .var 3]).imp
    (UniformBoundedPredicate.le (.card (.var 0) (.var 3)) (.var 2))).allBound
      (UniformBoundedFunction.exp2 (.var 0))

noncomputable def tripleSet : UniformBoundedPredicate.{u} 2 :=
  (UniformBoundedPredicate.lt (.var 1) (UniformBoundedFunction.tripleBound (.var 0)).exp2).and
    (((UniformBoundedPredicate.eq (.bit (.var 1) (.var 2)) (.const 1)).imp
      (PairProductSyntax.tripleBelow.comp ![.var 0, .var 2])).allBound
        (.tripleBound (.var 0)))

variable {M : Type u} [ExpArith M]

@[simp] theorem eval_isClique (v : Fin 3 → M) :
    isClique.{u}.eval v ↔ IsTripleClique (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [isClique, cliqueBody, IsTripleClique]

@[simp] theorem eval_cliqueBound (v : Fin 3 → M) :
    cliqueBound.{u}.eval v ↔ CliqueBound (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [cliqueBound, CliqueBound]

@[simp] theorem eval_tripleSet (v : Fin 2 → M) :
    tripleSet.{u}.eval v ↔ TripleSet (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [tripleSet, TripleSet, PairProductSyntax.tripleBelow, TripleBelow,
    tripleFirst, tripleSecond, tripleThird]

end TripleSyntax

end Pigeonhole_Principle
