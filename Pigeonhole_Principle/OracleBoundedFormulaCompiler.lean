module

public import Pigeonhole_Principle.OracleProgramCompilation
public import Pigeonhole_Principle.OracleProgramQuantifiers

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

theorem exists_boundedFormulaProgram {m k : ℕ} (φ : L2Formula m k) (hφ : φ.IsSigma0) :
    ∀ {r : ℕ} (V : Fin m → UniformBoundedFunction.{u} r),
      ∃ C : UniformBoundedFunction.{u} r,
        ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
          (params : Fin r → M) (x : M) (v : Fin m → M),
          (∀ i, Computes Z ((V i).eval params) x (v i)) →
          Computes Z (C.eval params) x (truthValue (φ.Holds v (fun _ ↦ Z))) := by
  induction hφ with
  | falsum =>
    intro r V
    refine ⟨literalCode (.const 0), ?_⟩
    intro M _ Z hI params x v _hV
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    simpa only [eval_literalCode, UniformBoundedFunction.eval_const, Nat.cast_zero,
      L2Formula.holds_falsum, truthValue_false] using computes_literal hI0 Z 0 x
  | eq s t =>
    intro r V
    refine ⟨binaryCode 7 (termProgram V s) (termProgram V t), ?_⟩
    intro M _ Z hI params x v hV
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    simpa only [eval_binaryCode, L2Formula.holds_eq] using
      (termProgram_correct hI0 V s params x v hV).eq hI0
        (termProgram_correct hI0 V t params x v hV)
  | le s t =>
    intro r V
    refine ⟨binaryCode 8 (termProgram V s) (termProgram V t), ?_⟩
    intro M _ Z hI params x v hV
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    simpa only [eval_binaryCode, L2Formula.holds_le] using
      (termProgram_correct hI0 V s params x v hV).le hI0
        (termProgram_correct hI0 V t params x v hV)
  | mem j t =>
    intro r V
    refine ⟨nodeCode 9 (termProgram V t), ?_⟩
    intro M _ Z hI params x v hV
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    simpa only [eval_nodeCode, L2Formula.holds_mem] using
      (termProgram_correct hI0 V t params x v hV).oracle hI0
  | imp _ _ ihφ ihψ =>
    intro r V
    obtain ⟨C, hC⟩ := ihφ V
    obtain ⟨D, hD⟩ := ihψ V
    refine ⟨binaryCode 11 C D, ?_⟩
    intro M _ Z hI params x v hV
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    simpa only [eval_binaryCode, L2Formula.holds_imp] using
      (hC Z hI params x v hV).implies_truth hI0 (hD Z hI params x v hV)
  | @bdAllLe m k b ψ _ ih =>
    intro r V
    obtain ⟨C, hC⟩ := ih (liftVariables V)
    let A := binaryCode 2 (termProgram V b) (literalCode (.const 1))
    refine ⟨binaryCode 12 A C, ?_⟩
    intro M _ Z hI params x v hV
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    have hbound : Computes Z (A.eval params) x (b.eval v + 1) := by
      simpa only [A, eval_binaryCode, eval_literalCode, UniformBoundedFunction.eval_const,
        Nat.cast_one] using (termProgram_correct hI0 V b params x v hV).add hI0
          (computes_literal hI0 Z 1 x)
    have hbody (j : M) (_hj : j < b.eval v + 1) :
        Computes Z (C.eval params) (mPair j x) (truthValue (ψ.Holds (Fin.snoc v j) (fun _ ↦ Z))) :=
      hC Z hI params (mPair j x) (Fin.snoc v j) (liftVariables_correct hI0 V params x v hV j)
    simpa only [eval_binaryCode, L2Formula.holds_bdAllLe, lt_add_one_iff] using hbound.all hI hbody
  | @bdExLe m k b ψ _ ih =>
    intro r V
    obtain ⟨C, hC⟩ := ih (liftVariables V)
    let A := binaryCode 2 (termProgram V b) (literalCode (.const 1))
    refine ⟨binaryCode 13 A C, ?_⟩
    intro M _ Z hI params x v hV
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
    have hbound : Computes Z (A.eval params) x (b.eval v + 1) := by
      simpa only [A, eval_binaryCode, eval_literalCode, UniformBoundedFunction.eval_const,
        Nat.cast_one] using (termProgram_correct hI0 V b params x v hV).add hI0
          (computes_literal hI0 Z 1 x)
    have hbody (j : M) (_hj : j < b.eval v + 1) :
        Computes Z (C.eval params) (mPair j x) (truthValue (ψ.Holds (Fin.snoc v j) (fun _ ↦ Z))) :=
      hC Z hI params (mPair j x) (Fin.snoc v j) (liftVariables_correct hI0 V params x v hV j)
    simpa only [eval_binaryCode, L2Formula.holds_bdExLe, lt_add_one_iff] using hbound.ex hI hbody

end Pigeonhole_Principle.OracleProgram
