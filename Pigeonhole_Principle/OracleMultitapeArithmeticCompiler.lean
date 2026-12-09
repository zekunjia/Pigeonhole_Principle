module

public import Pigeonhole_Principle.OracleMultitapeRunSyntax
public import Pigeonhole_Principle.OracleSigmaCompiler
public import Pigeonhole_Principle.OracleProgramInputs

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

universe u

theorem haltingPredicate_params {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (r : ℕ) (Z : Set M) (e x y t : M) :
    (haltingPredicate r).eval Z (Fin.append ![e] ![x, y, t]) ↔ Halts r Z e x y t := by
  rw [eval_haltingPredicate hI0]
  simp [Fin.append]
  rfl

theorem exists_arithmetic_compiler (r : ℕ) :
    ∃ C : UniformBoundedFunction.{u} 1,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (e x y : M), OracleProgram.Computes Z (C.eval ![e]) x y ↔ Computes r Z e x y := by
  obtain ⟨C, hC⟩ := OracleProgram.exists_sigma_graph_program (p := 1) (haltingPredicate r)
  refine ⟨C, ?_⟩
  intro M _ Z hI e x y
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hfun : ∀ x y t y' t' : M,
      (haltingPredicate r).eval Z (Fin.append ![e] ![x, y, t]) →
      (haltingPredicate r).eval Z (Fin.append ![e] ![x, y', t']) → y = y' := by
    intro x y t y' t' ht ht'
    exact Computes.deterministic hI0
      ⟨t, (haltingPredicate_params hI0 r Z e x y t).mp ht⟩
      ⟨t', (haltingPredicate_params hI0 r Z e x y' t').mp ht'⟩
  simpa only [haltingPredicate_params hI0, Computes] using hC Z hI ![e] hfun x y

noncomputable def arithmeticCompiler (r : ℕ) : UniformBoundedFunction.{u} 1 :=
  Classical.choose (exists_arithmetic_compiler r)

noncomputable def compileToArithmetic {M : Type u} [ExpArith M] (r : ℕ) (e : M) : M :=
  (arithmeticCompiler r).eval ![e]

theorem computes_compileToArithmetic_iff {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (r : ℕ) (e x y : M) :
    OracleProgram.Computes Z (compileToArithmetic r e) x y ↔ Computes r Z e x y :=
  Classical.choose_spec (exists_arithmetic_compiler r) Z hI e x y

theorem total_compileToArithmetic_iff {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (r : ℕ) (e : M) :
    OracleProgram.Total (compileToArithmetic r e) Z ↔ Total r Z e := by
  simp only [OracleProgram.Total, Total, computes_compileToArithmetic_iff hI]

theorem compileToArithmetic_primrec (r : ℕ) : Primrec (fun e : ℕ ↦ compileToArithmetic r e) := by
  have hparams : Primrec (fun e : ℕ ↦ (![e] : Fin 1 → ℕ)) := by
    apply Primrec.fin_curry.mpr
    exact Primrec.fst.of_eq (fun v ↦ by
      obtain ⟨e, i⟩ := v
      fin_cases i
      rfl)
  exact (arithmeticCompiler r).primrec_eval.comp hparams

end Pigeonhole_Principle.OracleMultitape
