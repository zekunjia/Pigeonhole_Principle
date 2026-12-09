module

public import Pigeonhole_Principle.BinaryStringDefinability
public import Pigeonhole_Principle.UniformBoundedMasks

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

universe u

namespace Uniform

noncomputable def length {r : ℕ} (S : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  S.unpairLeft

noncomputable def value {r : ℕ} (S : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  S.unpairRight

noncomputable def mk {r : ℕ} (N V : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  N.pair V

noncomputable def bit {r : ℕ} (S X : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r :=
  .bit (value S) ((length S).subM (X.add (.const 1)))

noncomputable def valid {r : ℕ} (S : UniformBoundedFunction.{u} r) : UniformBoundedPredicate.{u} r :=
  .lt (value S) (length S).exp2

@[simp] theorem eval_length {M : Type u} [ExpArith M] {r : ℕ}
    (S : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (length S).eval v = BinaryString.length (S.eval v) := rfl

@[simp] theorem eval_value {M : Type u} [ExpArith M] {r : ℕ}
    (S : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (value S).eval v = BinaryString.value (S.eval v) := rfl

@[simp] theorem eval_mk {M : Type u} [ExpArith M] {r : ℕ}
    (N V : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (mk N V).eval v = BinaryString.mk (N.eval v) (V.eval v) := rfl

@[simp] theorem eval_bit {M : Type u} [ExpArith M] {r : ℕ}
    (S X : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (bit S X).eval v = BinaryString.bit (S.eval v) (X.eval v) := by
  simp only [bit, UniformBoundedFunction.eval_bit, eval_value,
    UniformBoundedFunction.eval_subM, eval_length, UniformBoundedFunction.eval_add,
    UniformBoundedFunction.eval_const, Nat.cast_one]
  rfl

@[simp] theorem eval_valid {M : Type u} [ExpArith M] {r : ℕ}
    (S : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (valid S).eval v ↔ Valid (S.eval v) := by
  simp only [valid, UniformBoundedPredicate.eval_lt, eval_value,
    UniformBoundedFunction.eval_exp2, eval_length, Valid]

noncomputable def prefixPredicate : UniformBoundedPredicate.{u} 2 :=
  (valid (.var 0)).and ((valid (.var 1)).and
    ((UniformBoundedPredicate.le (length (.var 0)) (length (.var 1))).and
      ((UniformBoundedPredicate.eq (bit (.var 0) (.var 2)) (bit (.var 1) (.var 2))).allBound
        (length (.var 0)))))

theorem eval_prefix {M : Type u} [ExpArith M] (v : Fin 2 → M) :
    prefixPredicate.eval v ↔ Prefix (v 0) (v 1) := by
  simp only [prefixPredicate, UniformBoundedPredicate.eval_and, eval_valid,
    UniformBoundedFunction.eval_var, UniformBoundedPredicate.eval_le, eval_length,
    UniformBoundedPredicate.eval_allBound, UniformBoundedPredicate.eval_eq, eval_bit]
  rfl

noncomputable def prefixAt {r : ℕ} (S T : UniformBoundedFunction.{u} r) :
    UniformBoundedPredicate.{u} r := prefixPredicate.comp ![S, T]

@[simp] theorem eval_prefixAt {M : Type u} [ExpArith M] {r : ℕ}
    (S T : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (prefixAt S T).eval v ↔ Prefix (S.eval v) (T.eval v) := by
  rw [prefixAt, UniformBoundedPredicate.eval_comp, eval_prefix]
  rfl

end Uniform

end Pigeonhole_Principle.BinaryString
