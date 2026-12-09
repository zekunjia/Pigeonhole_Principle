module

public import Pigeonhole_Principle.OracleTuringTraces
public import Pigeonhole_Principle.OracleSigmaCompiler
public import Pigeonhole_Principle.OracleProgramInputs

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

universe u

theorem haltingPredicate_params {M : Type u} [ExpArith M]
    (Z : Set M) (e x y t : M) :
    haltingPredicate.eval Z (Fin.append ![e] ![x, y, t]) ↔ Halts Z e x y t := by
  rw [eval_haltingPredicate]
  simp [Fin.append]
  rfl

theorem exists_arithmetic_compiler :
    ∃ C : UniformBoundedFunction.{u} 1,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (e x y : M), OracleProgram.Computes Z (C.eval ![e]) x y ↔ Computes Z e x y := by
  obtain ⟨C, hC⟩ := OracleProgram.exists_sigma_graph_program (p := 1) haltingPredicate
  refine ⟨C, ?_⟩
  intro M _ Z hI e x y
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hfun : ∀ x y t y' t' : M,
      haltingPredicate.eval Z (Fin.append ![e] ![x, y, t]) →
      haltingPredicate.eval Z (Fin.append ![e] ![x, y', t']) → y = y' := by
    intro x y t y' t' ht ht'
    exact Computes.deterministic hI0
      ⟨t, (haltingPredicate_params Z e x y t).mp ht⟩
      ⟨t', (haltingPredicate_params Z e x y' t').mp ht'⟩
  simpa only [haltingPredicate_params, Computes] using hC Z hI ![e] hfun x y

noncomputable def arithmeticCompiler : UniformBoundedFunction.{u} 1 :=
  Classical.choose exists_arithmetic_compiler

noncomputable def compile {M : Type u} [ExpArith M] (e : M) : M :=
  arithmeticCompiler.eval ![e]

theorem computes_compile_iff {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (e x y : M) :
    OracleProgram.Computes Z (compile e) x y ↔ Computes Z e x y :=
  Classical.choose_spec exists_arithmetic_compiler Z hI e x y

theorem total_compile_iff {M : Type u} [ExpArith M] {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (e : M) :
    OracleProgram.Total (compile e) Z ↔ Total Z e := by
  simp only [OracleProgram.Total, Total, computes_compile_iff hI]

theorem compile_primrec : Primrec (fun e : ℕ ↦ compile e) := by
  have hparams : Primrec (fun e : ℕ ↦ (![e] : Fin 1 → ℕ)) := by
    apply Primrec.fin_curry.mpr
    exact Primrec.fst.of_eq (fun v ↦ by
      obtain ⟨e, i⟩ := v
      fin_cases i
      rfl)
  exact arithmeticCompiler.primrec_eval.comp hparams

end Pigeonhole_Principle.OracleTuring
