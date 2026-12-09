module

public import Pigeonhole_Principle.UniformBinaryStrings
public import Pigeonhole_Principle.UniformBoundedTransfer
public import Pigeonhole_Principle.UniformBoundedDivision

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace BinaryString.Uniform

noncomputable def restrict {r : ℕ} (S L : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r :=
  mk L ((value S).divM ((length S).subM L).exp2)

@[simp] theorem eval_restrict {M : Type u} [ExpArith M] {r : ℕ}
    (S L : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (restrict S L).eval v = BinaryString.restrict (S.eval v) (L.eval v) := rfl

end BinaryString.Uniform

namespace IsSigmaElementary

variable {M N : Type u} [ExpArith M] [ExpArith N] {k : ℕ} {e : M → N}
    (he : IsSigmaElementary k e) (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)

include he hM0 hN0

theorem uniformBoundedPredicate_iff {r : ℕ} (P : UniformBoundedPredicate.{u} r)
    (v : Fin r → M) : P.eval v ↔ P.eval (e ∘ v) :=
  (P.holds_iff hM0 v).symm.trans ((he.delta0 P.delta0 v).trans (P.holds_iff hN0 (e ∘ v)))

theorem map_binaryString_length (σ : M) :
    e (BinaryString.length σ) = BinaryString.length (e σ) :=
  he.map_uniformBoundedFunction hM0 hN0 (BinaryString.Uniform.length (.var 0)) ![σ]

theorem map_binaryString_value (σ : M) :
    e (BinaryString.value σ) = BinaryString.value (e σ) :=
  he.map_uniformBoundedFunction hM0 hN0 (BinaryString.Uniform.value (.var 0)) ![σ]

theorem map_binaryString_mk (L v : M) :
    e (BinaryString.mk L v) = BinaryString.mk (e L) (e v) :=
  he.map_uniformBoundedFunction hM0 hN0 (BinaryString.Uniform.mk (.var 0) (.var 1)) ![L, v]

theorem map_binaryString_bit (σ x : M) :
    e (BinaryString.bit σ x) = BinaryString.bit (e σ) (e x) := by
  simpa only [BinaryString.Uniform.eval_bit, UniformBoundedFunction.eval_var,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
    he.map_uniformBoundedFunction hM0 hN0 (BinaryString.Uniform.bit (.var 0) (.var 1)) ![σ, x]

theorem map_binaryString_restrict (σ L : M) :
    e (BinaryString.restrict σ L) = BinaryString.restrict (e σ) (e L) :=
  he.map_uniformBoundedFunction hM0 hN0 (BinaryString.Uniform.restrict (.var 0) (.var 1)) ![σ, L]

theorem binaryString_valid_iff (σ : M) :
    BinaryString.Valid σ ↔ BinaryString.Valid (e σ) := by
  have hh := he.uniformBoundedPredicate_iff hM0 hN0
    (BinaryString.Uniform.valid (UniformBoundedFunction.var (0 : Fin 1))) ![σ]
  simpa only [BinaryString.Uniform.eval_valid, UniformBoundedFunction.eval_var,
    Function.comp_apply, Matrix.cons_val_zero] using hh

theorem binaryString_prefix_iff (σ τ : M) :
    BinaryString.Prefix σ τ ↔ BinaryString.Prefix (e σ) (e τ) := by
  have hh := he.uniformBoundedPredicate_iff hM0 hN0 BinaryString.Uniform.prefixPredicate ![σ, τ]
  simpa only [BinaryString.Uniform.eval_prefix, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hh

end IsSigmaElementary

end Pigeonhole_Principle
