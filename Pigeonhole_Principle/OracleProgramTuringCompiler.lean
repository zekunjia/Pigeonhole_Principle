module

public import Pigeonhole_Principle.OracleMultitapeSigmaCompiler
public import Pigeonhole_Principle.OracleMultitapeArithmeticCompiler

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

noncomputable def computationWitnessPredicate : UniformOraclePredicate.{u} 4 :=
  (tracePredicate.comp ![(UniformBoundedFunction.var 3).unpairLeft,
    (UniformBoundedFunction.var 3).unpairRight]).and
    (valueAt (UniformBoundedFunction.var 3).unpairLeft
      (UniformBoundedFunction.var 3).unpairRight (.var 0) (.var 1) (.var 2))

@[simp] theorem eval_computationWitnessPredicate {M : Type u} [ExpArith M]
    (Z : Set M) (v : Fin 4 → M) :
    computationWitnessPredicate.eval Z v ↔
      IsTrace Z (mUnpair1 (v 3)) (mUnpair2 (v 3)) ∧
        Value (mUnpair1 (v 3)) (mUnpair2 (v 3)) (v 0) (v 1) (v 2) := by
  simp [computationWitnessPredicate, valueAt]

theorem computes_iff_witness {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (e x y : M) :
    Computes Z e x y ↔ ∃ t : M, computationWitnessPredicate.eval Z ![e, x, y, t] := by
  constructor
  · rintro ⟨B, T, htrace, hvalue⟩
    refine ⟨mPair B T, ?_⟩
    rw [eval_computationWitnessPredicate]
    change IsTrace Z (mUnpair1 (mPair B T)) (mUnpair2 (mPair B T)) ∧
      Value (mUnpair1 (mPair B T)) (mUnpair2 (mPair B T)) e x y
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro htrace hvalue
  · rintro ⟨t, ht⟩
    refine ⟨mUnpair1 t, mUnpair2 t, ?_⟩
    exact (eval_computationWitnessPredicate Z ![e, x, y, t]).mp ht

end Pigeonhole_Principle.OracleProgram

namespace Pigeonhole_Principle.OracleMultitape

universe u

theorem exists_fixed_arithmetic_compiler :
    ∃ (r : ℕ) (C : UniformBoundedFunction.{u} 1),
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (e x y : M), Computes r Z (C.eval ![e]) x y ↔ OracleProgram.Computes Z e x y := by
  obtain ⟨r, C, hC⟩ := exists_sigma_graph_compiler OracleProgram.computationWitnessPredicate.{u}
  refine ⟨r, C, ?_⟩
  intro M _ Z hI e x y
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hfun : ∀ x y y' t t' : M,
      OracleProgram.computationWitnessPredicate.eval Z ![e, x, y, t] →
      OracleProgram.computationWitnessPredicate.eval Z ![e, x, y', t'] → y = y' := by
    intro x y y' t t' ht ht'
    exact OracleProgram.Computes.deterministic hI0
      ((OracleProgram.computes_iff_witness hI0 Z e x y).mpr ⟨t, ht⟩)
      ((OracleProgram.computes_iff_witness hI0 Z e x y').mpr ⟨t', ht'⟩)
  exact (hC Z hI e hfun x y).trans (OracleProgram.computes_iff_witness hI0 Z e x y).symm

noncomputable def arithmeticTapeCount : ℕ :=
  Classical.choose exists_fixed_arithmetic_compiler.{u}

noncomputable def fromArithmeticCompiler : UniformBoundedFunction.{u} 1 :=
  Classical.choose (Classical.choose_spec exists_fixed_arithmetic_compiler.{u})

noncomputable def compileFromArithmetic {M : Type u} [ExpArith M] (e : M) : M :=
  fromArithmeticCompiler.eval ![e]

theorem computes_compileFromArithmetic_iff {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (e x y : M) :
    Computes arithmeticTapeCount.{u} Z (compileFromArithmetic e) x y ↔
      OracleProgram.Computes Z e x y :=
  Classical.choose_spec (Classical.choose_spec exists_fixed_arithmetic_compiler.{u}) Z hI e x y

theorem total_compileFromArithmetic_iff {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (e : M) :
    Total arithmeticTapeCount.{u} Z (compileFromArithmetic e) ↔ OracleProgram.Total e Z := by
  simp only [Total, OracleProgram.Total, computes_compileFromArithmetic_iff hI]

theorem compileFromArithmetic_primrec : Primrec (fun e : ℕ ↦ compileFromArithmetic e) := by
  have hparams : Primrec (fun e : ℕ ↦ (![e] : Fin 1 → ℕ)) := by
    apply Primrec.fin_curry.mpr
    exact Primrec.fst.of_eq (fun v ↦ by
      obtain ⟨e, i⟩ := v
      fin_cases i
      rfl)
  exact fromArithmeticCompiler.primrec_eval.comp hparams

theorem uniform_numbering_equivalence :
    ∃ (r : ℕ) (C D : UniformBoundedFunction.{u} 1),
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (e x y : M),
        (Computes r Z (C.eval ![e]) x y ↔ OracleProgram.Computes Z e x y) ∧
        (OracleProgram.Computes Z (D.eval ![e]) x y ↔ Computes r Z e x y) := by
  refine ⟨arithmeticTapeCount.{u}, fromArithmeticCompiler, arithmeticCompiler arithmeticTapeCount.{u}, ?_⟩
  intro M _ Z hI e x y
  exact ⟨computes_compileFromArithmetic_iff hI e x y,
    computes_compileToArithmetic_iff hI arithmeticTapeCount.{u} e x y⟩

end Pigeonhole_Principle.OracleMultitape
