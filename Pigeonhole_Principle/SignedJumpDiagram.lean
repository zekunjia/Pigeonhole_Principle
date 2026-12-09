module

public import Pigeonhole_Principle.OracleProgramTuringCompiler
public import Pigeonhole_Principle.OracleEmptyInterpretation
public import Pigeonhole_Principle.UniformWitnessMatrix
public import Pigeonhole_Principle.UniformBoundedTransfer
public import Pigeonhole_Principle.OracleSigmaCompiler

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

universe u

noncomputable def signedJumpMatrix : UniformBoundedPredicate.{u} 2 :=
  let T := OracleProgram.computationWitnessPredicate.{u}
  (UniformBoundedPredicate.of_formula T.formula.eraseSets T.delta0.eraseSets).comp
    ![.var 0, .const 0, .const 0, .var 1]

theorem signedJumpMatrix_iff {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅) (q t : M) :
    signedJumpMatrix.eval ![q,t] ↔ OracleProgram.computationWitnessPredicate.eval ∅ ![q,0,0,t] := by
  let T := OracleProgram.computationWitnessPredicate.{u}
  change FOHolds T.formula.eraseSets _ ↔ T.eval ∅ _
  rw [L2Formula.holds_eraseSets]
  have hS : (fun _ : Fin 1 ↦ (∅ : Set M)) = ![∅] := by ext i; fin_cases i; rfl
  rw [hS]
  have hv : (fun i => ((![UniformBoundedFunction.var 0, .const 0, .const 0, .var 1] :
      Fin 4 → UniformBoundedFunction.{u} 2) i).eval ![q,t]) = ![q,0,0,t] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  exact T.holds_iff hI0 _ _

noncomputable def signedJumpFormula : FOFormula 1 := signedJumpMatrix.{u}.formula.ex

theorem signedJumpFormula_isSigma : signedJumpFormula.{u}.IsSigma 1 :=
  (L2Formula.IsSigma.of_isPi (L2Formula.IsPi.of_isSigma0 signedJumpMatrix.delta0)).ex

theorem signedJumpFormula_iff {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅) (q : M) :
    FOHolds signedJumpFormula.{u} ![q] ↔ OracleProgram.Computes ∅ q 0 0 := by
  rw [OracleProgram.computes_iff_witness hI0]
  change signedJumpMatrix.formula.ex.Holds ![q] (emptySetAssignment M) ↔ _
  rw [L2Formula.holds_ex]
  have hv (t : M) : Fin.snoc ![q] t = ![q,t] := by ext i; fin_cases i <;> rfl
  simp_rw [hv]
  exact exists_congr fun t ↦ (signedJumpMatrix.holds_iff hI0 _).trans (signedJumpMatrix_iff hI0 q t)

theorem exists_signedJump_reduction {p : ℕ} {φ : FOFormula p} (hφ : φ.IsSigma 1) :
    ∃ C : UniformBoundedFunction.{u} p, ∀ {M : Type u} [ExpArith M]
      (_hI : ModelsFirstOrderISigma 1 M) (v : Fin p → M),
      FOHolds φ v ↔ FOHolds signedJumpFormula.{u} ![C.eval v] := by
  obtain ⟨θ,hθ,spec⟩ := exists_uniform_single_ex_of_sigma_succ.{u} (n := 0) hφ
  let ρ : Fin (p+1) → Fin (p+3) := Fin.snoc (Fin.castAdd 3) (Fin.natAdd p (2 : Fin 3))
  let χ : FOFormula (p+3) := (L2Formula.eq (.var (Fin.natAdd p (1 : Fin 3))) .zero).and (θ.renameVars ρ)
  have hχ : χ.IsSigma0 := .and (.eq _ _) (L2Formula.IsSigma0.renameVars hθ ρ)
  let Q : UniformOraclePredicate.{u} (p+3) := .arithmetic (UniformBoundedPredicate.of_formula χ hχ)
  have hQ {M : Type u} [ExpArith M] (v : Fin p → M) (x y t : M) :
      Q.eval ∅ (Fin.append v ![x,y,t]) ↔ y = 0 ∧ FOHolds θ (Fin.snoc v t) := by
    change FOHolds χ _ ↔ _
    have args : Fin.append v ![x,y,t] ∘ ρ = Fin.snoc v t := by
      ext i
      cases i using Fin.lastCases <;> simp [ρ]
    simp [χ,FOHolds,L2Formula.holds_renameVars,args]
  obtain ⟨C,hC⟩ := OracleProgram.exists_sigma_graph_program (p := p) Q
  refine ⟨C,?_⟩
  intro M _ hI v
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  rw [signedJumpFormula_iff hI0, hC ∅ (oracleISigma_empty_of_firstOrder hI) v (by
    intro x y t y' t' h h'; exact ((hQ v x y t).mp h).1.trans ((hQ v x y' t').mp h').1.symm)]
  have h := spec M hI0 v (emptySetAssignment M)
  change FOHolds φ v ↔ ∃ w : M, FOHolds θ (Fin.snoc v w) at h
  exact h.trans (exists_congr fun w ↦ (and_iff_right (rfl : (0:M) = 0)).symm.trans (hQ v 0 0 w).symm)

theorem sigmaElementary_iff_signedJump {M N : Type u} [ExpArith M] [ExpArith N]
    (hM : ModelsFirstOrderISigma 1 M) (hN : ModelsFirstOrderISigma 1 N)
    {e : M → N} (h₀ : IsSigmaElementary 0 e) :
    IsSigmaElementary 1 e ↔ ∀ q : M,
      FOHolds signedJumpFormula.{u} ![q] ↔ FOHolds signedJumpFormula.{u} ![e q] := by
  constructor
  · intro h q
    have hh := h signedJumpFormula signedJumpFormula_isSigma ![q]
    have hv : e ∘ ![q] = ![e q] := by ext i; fin_cases i; rfl
    simpa only [hv] using hh
  · intro h p φ hφ v
    obtain ⟨C,hh⟩ := exists_signedJump_reduction.{u} hφ
    have heq := h₀.map_uniformBoundedFunction ((modelsFirstOrderISigma_iff 0 M).mp hM.zero)
      ((modelsFirstOrderISigma_iff 0 N).mp hN.zero) C v
    simpa only [← heq] using (hh hM v).trans ((h (C.eval v)).trans (heq.symm ▸ (hh hN (e ∘ v)).symm))

end Pigeonhole_Principle.UniversalSequence
