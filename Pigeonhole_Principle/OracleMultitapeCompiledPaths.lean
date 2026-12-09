module

public import Pigeonhole_Principle.OracleMultitapeUniformCompiler
public import Pigeonhole_Principle.OracleMultitapeStepChecker

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

variable {r : ℕ} {M : Type u} [ExpArith M] {Z : Set M}

theorem encodedStep_representCode_iff (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (a b : M) :
    EncodedStep Z (compileTable P) (representCode (r := r) a) b ↔ intermediateCode Z P a = b := by
  have hn := (encodedStep_represent_intermediate hI0 Z P a).1
  simp only [EncodedStep, hn, true_and, intermediateCode]

theorem intermediateCode_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦ intermediateCode Z P (v 0) = v 1) := by
  have hrepr : Delta0Function (fun v : Fin 2 → M ↦ representCode (r := r) (v 0)) :=
    ((Syntax.representation r (.var 0)).delta0 hI0).congr (fun v ↦ by simp)
  have h := ((MachineSyntax.stepPredicate r).definable hI0 Z).comp
    ![fun _ : Fin 2 → M ↦ (compileTable P).encode,
      fun v ↦ representCode (r := r) (v 0), fun v ↦ v 1]
    (by intro j; fin_cases j
        · exact .const (compileTable P).encode
        · exact hrepr
        · exact .var 1)
  exact h.congr (fun v ↦ by
    simp [MachineSyntax.eval_stepPredicate hI0, CodedProgram.decode_encode hI0,
      encodedStep_representCode_iff hI0])

theorem compile_coded_path (hI : ModelsOracleISigma 1 M Z)
    (P : OracleCounter.CodedProgram r M) (K C N a b : M)
    (h : CodedOraclePath.IsPath (OracleCounter.EncodedNumericStep Z P) K C N a b)
    (ha : mUnpair1 a ≤ sourceControlBound P) :
    ∃ L D : M, CodedOraclePath.IsPath (EncodedStep Z (compileTable P)) L D (2 * N)
      (representCode (r := r) a) (representCode (r := r) b) ∧
      (∀ j ≤ N, seqAt L D (2 * j) = representCode (r := r) (seqAt K C j)) ∧
      (∀ j < N, seqAt L D (2 * j + 1) = intermediateCode Z P (seqAt K C j)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hseq : Delta0Function (fun v : Fin 2 → M ↦ seqAt K C (v 0)) :=
    .seq hI0 (.const K) (.const C) (.var 0)
  have hF : Delta0Function (fun v : Fin 2 → M ↦ representCode (r := r) (seqAt K C (v 0))) :=
    ((representCode_definable (r := r) hI0).comp
      ![fun v : Fin 2 → M ↦ seqAt K C (v 0)]
      (by intro j; fin_cases j; exact hseq)).congr (fun _ ↦ rfl)
  have hG := (intermediateCode_definable hI0 Z P).comp
    ![fun v : Fin 2 → M ↦ seqAt K C (v 0), fun v ↦ v 1]
    (by intro j; fin_cases j
        · exact hseq
        · exact .var 1)
  have hcontrols := sourcePath_controls hI0 Z P K C N a b h ha
  obtain ⟨L, D, hp, heven, hodd⟩ := CodedOraclePath.exists_interleaved_path hI
    (.of_delta0 (hF.eq (.var 1)))
    (hG.congr (fun _ ↦ Iff.rfl)) N
    (fun j _ ↦ encodedStep_represent_intermediate hI0 Z P (seqAt K C j))
    (fun j hj ↦ encodedStep_intermediate_represent hI0 Z P _ _
      (h.2.2.2 j hj) (hcontrols j hj.le))
  exact ⟨L, D, by simpa only [h.2.1, h.2.2.1] using hp, heven, hodd⟩

end Pigeonhole_Principle.OracleMultitape
