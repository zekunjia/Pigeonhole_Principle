module

public import Pigeonhole_Principle.CertificateBadFamilies
public import Pigeonhole_Principle.OracleCertificateCompiler

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

noncomputable def refutedInputs : Fin 3 → UniformBoundedFunction.{u} 5 :=
  ![.var 0, .pair (.var 1) (.pair (.var 2) (.pair (.var 3) (.unpairLeft (.var 4)))),
    .unpairRight (.var 4)]

theorem eval_refutedInputs (v : Fin 5 → M) :
    (fun j ↦ (refutedInputs j).eval v) =
      ![v 0, input (v 1) (v 2) (v 3) (mUnpair1 (v 4)), mUnpair2 (v 4)] := by
  funext j
  fin_cases j <;> rfl

noncomputable def refutedPredicate : UniformOraclePredicate.{u} 5 :=
  (UniformOraclePredicate.of_formula OracleProgram.rejectionFormula.{u}
    OracleProgram.rejectionFormula_delta0).comp refutedInputs

theorem eval_refutedPredicate (Z : Set M) (v : Fin 5 → M) :
    refutedPredicate.eval Z v ↔
      Refuted OracleProgram.rejectionFormula.{u} Z (v 0) (v 1) (v 2) (v 3) (v 4) := by
  rw [refutedPredicate, UniformOraclePredicate.eval_comp, eval_refutedInputs]
  rfl

def Good (e : M) (Z : Set M) (k n q : M) : Prop :=
  ∀ s < exp2 (n + 1), Bad k s → ∃ m < n + 1, bitM s m = 1 ∧
    ∃ v < q, Refuted OracleProgram.rejectionFormula.{u} Z e k (mUnpair1 m) (mUnpair2 m) v

noncomputable def goodPredicate : UniformOraclePredicate.{u} 4 :=
  (((UniformOraclePredicate.arithmetic
      (badPredicate.comp ![.var 1, .var 4])).imp
      (((UniformOraclePredicate.arithmetic
          (UniformBoundedPredicate.eq (.bit (.var 4) (.var 5)) (.const 1))).and
        ((refutedPredicate.comp ![.var 0, .var 1, .unpairLeft (.var 5),
          .unpairRight (.var 5), .var 6]).exBound (.var 3))).exBound
            ((UniformBoundedFunction.var 2).add (.const 1)))).allBound
      ((UniformBoundedFunction.var 2).add (.const 1)).exp2)

theorem eval_goodPredicate (Z : Set M) (v : Fin 4 → M) :
    goodPredicate.eval Z v ↔ Good (v 0) Z (v 1) (v 2) (v 3) := by
  simp only [goodPredicate, UniformOraclePredicate.eval_allBound,
    UniformBoundedFunction.eval_exp2, UniformBoundedFunction.eval_add,
    UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_const, Nat.cast_one,
    UniformOraclePredicate.eval_imp, UniformOraclePredicate.eval_arithmetic,
    UniformBoundedPredicate.eval_comp, eval_badPredicate, UniformOraclePredicate.eval_exBound,
    UniformOraclePredicate.eval_and, UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_bit, UniformOraclePredicate.eval_comp, eval_refutedPredicate]
  rfl

noncomputable def witnessProgram (z : M) : M := mUnpair1 z
noncomputable def witnessOriginal (z : M) : M := mUnpair1 (mUnpair2 z)
noncomputable def witnessPair (z : M) : M := mUnpair1 (mUnpair2 (mUnpair2 z))
noncomputable def witnessBound (z : M) : M := mUnpair2 (mUnpair2 (mUnpair2 z))

noncomputable def universalWitness (e w n q : M) : M := mPair e (mPair w (mPair n q))

def UniversalMatrix (Z : Set M) (i σ z v : M) : Prop :=
  witnessPair z = mPair σ (witnessOriginal z) ∧
    exp2 (witnessPair z + 1) ≤ witnessBound z ∧
    Good (witnessProgram z) Z (i + witnessProgram z + 2) (witnessPair z) (witnessBound z) ∧
    ¬ Refuted OracleProgram.rejectionFormula.{u} Z (witnessProgram z)
      (i + witnessProgram z + 2) σ (witnessOriginal z) v

noncomputable def programFunction {r : ℕ} (Z : UniformBoundedFunction.{u} r) := Z.unpairLeft
noncomputable def originalFunction {r : ℕ} (Z : UniformBoundedFunction.{u} r) := Z.unpairRight.unpairLeft
noncomputable def pairFunction {r : ℕ} (Z : UniformBoundedFunction.{u} r) := Z.unpairRight.unpairRight.unpairLeft
noncomputable def boundFunction {r : ℕ} (Z : UniformBoundedFunction.{u} r) := Z.unpairRight.unpairRight.unpairRight

noncomputable def universalMatrixPredicate : UniformOraclePredicate.{u} 4 :=
  (UniformOraclePredicate.arithmetic
    (UniformBoundedPredicate.eq (pairFunction (.var 2))
      (.pair (.var 1) (originalFunction (.var 2))))).and
  ((UniformOraclePredicate.arithmetic
    (UniformBoundedPredicate.le ((pairFunction (.var 2)).add (.const 1)).exp2
      (boundFunction (.var 2)))).and
  ((goodPredicate.comp ![programFunction (.var 2),
    ((UniformBoundedFunction.var 0).add (programFunction (.var 2))).add (.const 2),
    pairFunction (.var 2), boundFunction (.var 2)]).and
  (refutedPredicate.comp ![programFunction (.var 2),
    ((UniformBoundedFunction.var 0).add (programFunction (.var 2))).add (.const 2),
    .var 1, originalFunction (.var 2), .var 3]).not))

theorem eval_universalMatrixPredicate (Z : Set M) (v : Fin 4 → M) :
    universalMatrixPredicate.eval Z v ↔ UniversalMatrix Z (v 0) (v 1) (v 2) (v 3) := by
  simp only [universalMatrixPredicate, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_arithmetic, UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_pair, UniformBoundedPredicate.eval_le,
    UniformBoundedFunction.eval_exp2, UniformBoundedFunction.eval_add,
    UniformBoundedFunction.eval_const, Nat.cast_one,
    UniformOraclePredicate.eval_comp, eval_goodPredicate, UniformOraclePredicate.eval_not,
    eval_refutedPredicate, UniformBoundedFunction.eval_var]
  simp [UniversalMatrix, programFunction, originalFunction, pairFunction, boundFunction,
    witnessProgram, witnessOriginal, witnessPair, witnessBound]

theorem exists_universalIndex :
    ∃ D : UniformBoundedFunction.{u} 0,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (i σ z : M),
        Randomness.Cert (D.eval Fin.elim0) Z i σ z ↔ ∀ v : M, UniversalMatrix Z i σ z v := by
  obtain ⟨D, hD⟩ := OracleProgram.exists_certificateCompiler
    (p := 0) universalMatrixPredicate.formula universalMatrixPredicate.delta0
  refine ⟨D, fun {M} _ Z hI i σ z ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  refine (hD Z hI Fin.elim0 i σ z).trans (forall_congr' fun v ↦ ?_)
  exact (universalMatrixPredicate.holds_iff hI0 Z _).trans (eval_universalMatrixPredicate Z _)

noncomputable def universalIndex : UniformBoundedFunction.{u} 0 :=
  Classical.choose exists_universalIndex

theorem universalIndex_spec (Z : Set M) (hI : ModelsOracleISigma 1 M Z) (i σ z : M) :
    Randomness.Cert (universalIndex.eval Fin.elim0) Z i σ z ↔
      ∀ v : M, UniversalMatrix Z i σ z v :=
  Classical.choose_spec exists_universalIndex Z hI i σ z

end Pigeonhole_Principle.Certificate
