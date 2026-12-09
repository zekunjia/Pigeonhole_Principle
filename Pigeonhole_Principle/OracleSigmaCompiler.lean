module

public import Pigeonhole_Principle.OracleProgramMinimization
public import Pigeonhole_Principle.OracleBoundedDeciders
public import Pigeonhole_Principle.UniformBoundedPrimitiveRecursive

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

noncomputable def witnessSearchArguments (p : ℕ) :
    Fin (p + 3) → UniformBoundedFunction.{u} (p + 2) :=
  Fin.addCases (fun i ↦ .var (Fin.castAdd 2 i))
    ![.var (Fin.natAdd p 1),
      (UniformBoundedFunction.var (Fin.natAdd p 0)).unpairLeft,
      (UniformBoundedFunction.var (Fin.natAdd p 0)).unpairRight]

noncomputable def witnessSearchPredicate {p : ℕ}
    (P : UniformOraclePredicate.{u} (p + 3)) : UniformOraclePredicate.{u} (p + 2) :=
  P.comp (witnessSearchArguments p)

theorem eval_witnessSearchPredicate {M : Type u} [ExpArith M] {p : ℕ}
    (P : UniformOraclePredicate.{u} (p + 3)) (Z : Set M)
    (params : Fin p → M) (z x : M) :
    (witnessSearchPredicate P).eval Z (Fin.append params ![z, x]) ↔
      P.eval Z (Fin.append params ![x, mUnpair1 z, mUnpair2 z]) := by
  rw [witnessSearchPredicate, UniformOraclePredicate.eval_comp]
  have henv :
      (fun i ↦ (witnessSearchArguments p i).eval (Fin.append params ![z, x])) =
        Fin.append params ![x, mUnpair1 z, mUnpair2 z] := by
    funext i
    refine Fin.addCases (fun j ↦ by simp [witnessSearchArguments]) (fun j ↦ ?_) i
    fin_cases j <;> simp [witnessSearchArguments]
  rw [henv]

theorem exists_sigma_choice_program {p : ℕ}
    (P : UniformOraclePredicate.{u} (p + 3)) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M) (x : M),
        (∀ y : M, Computes Z (C.eval params) x y →
          ∃ t : M, P.eval Z (Fin.append params ![x, y, t])) ∧
        ((∃ y t : M, P.eval Z (Fin.append params ![x, y, t])) →
          ∃ y : M, Computes Z (C.eval params) x y) := by
  let Q := witnessSearchPredicate P
  obtain ⟨D, hD⟩ := exists_bounded_decider (p := p) (q := 2) Q.not.formula Q.not.delta0
  refine ⟨nodeCode 5 (nodeCode 15 D), ?_⟩
  intro M _ Z hI params x
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hD' (z : M) : Computes Z (D.eval params) (mPair z x)
      (truthValue (¬ Q.eval Z (Fin.append params ![z, x]))) := by
    have h := hD Z hI params ![z, x]
    change Computes Z (D.eval params) (mPair z x)
      (truthValue (OracleHolds Q.not.formula (Fin.append params ![z, x]) Z)) at h
    rw [Q.not.holds_iff hI0 Z] at h
    exact h
  constructor
  · intro y hy
    simp only [eval_nodeCode] at hy
    obtain ⟨z, hz, hy⟩ := hy.unpairLeft_inv hI0
    have hzero := hz.minimize_zero hI0
    have heq := hzero.deterministic hI0 (hD' z)
    have hQ : Q.eval Z (Fin.append params ![z, x]) :=
      Classical.not_not.mp ((truthValue_eq_zero _).mp heq.symm)
    refine ⟨mUnpair2 z, ?_⟩
    rw [hy]
    exact (eval_witnessSearchPredicate P Z params z x).mp hQ
  · rintro ⟨y, t, hP⟩
    have hdef : OracleDelta0Definable Z (fun v : Fin 1 → M ↦
        Q.eval Z (Fin.append params ![v 0, x])) := by
      apply (Q.definable hI0 Z).comp
        (fun i v ↦ Fin.append params ![v 0, x] i)
      intro i
      refine Fin.addCases (fun j ↦ by
        simpa only [Fin.append_left] using (Delta0Function.const (n := 1) (params j)))
        (fun j ↦ ?_) i
      fin_cases j
      · simpa using (Delta0Function.var (0 : Fin 1))
      · simpa using (Delta0Function.const (n := 1) x)
    have hex : ∃ z : M, Q.eval Z (Fin.append params ![z, x]) := by
      refine ⟨mPair y t, ?_⟩
      apply (eval_witnessSearchPredicate P Z params (mPair y t) x).mpr
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hP
    obtain ⟨z, hz, hmin⟩ := hdef.exists_least hI.zero hex
    have hzero : Computes Z (D.eval params) (mPair z x) 0 := by
      simpa only [Matrix.cons_val_zero,
        (truthValue_eq_zero (M := M) (¬ Q.eval Z (Fin.append params ![z, x]))).mpr
          (not_not.mpr hz)] using hD' z
    have hbefore (j : M) (hj : j < z) : Computes Z (D.eval params) (mPair j x) 1 := by
      simpa only [Matrix.cons_val_zero,
        (truthValue_eq_one (M := M) (¬ Q.eval Z (Fin.append params ![j, x]))).mpr
          (hmin j hj)] using hD' j
    have hsearch := hzero.minimize hI hbefore
    refine ⟨mUnpair1 z, ?_⟩
    simpa only [eval_nodeCode] using hsearch.unpairLeft hI0

theorem exists_sigma_graph_program {p : ℕ}
    (P : UniformOraclePredicate.{u} (p + 3)) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M)
        (_hfun : ∀ x y t y' t' : M,
          P.eval Z (Fin.append params ![x, y, t]) →
          P.eval Z (Fin.append params ![x, y', t']) → y = y') (x y : M),
        Computes Z (C.eval params) x y ↔
          ∃ t : M, P.eval Z (Fin.append params ![x, y, t]) := by
  obtain ⟨C, hC⟩ := exists_sigma_choice_program P
  refine ⟨C, ?_⟩
  intro M _ Z hI params hfun x y
  obtain ⟨hsound, hcomplete⟩ := hC Z hI params x
  constructor
  · exact hsound y
  · rintro ⟨t, ht⟩
    obtain ⟨y', hy'⟩ := hcomplete ⟨y, t, ht⟩
    obtain ⟨t', ht'⟩ := hsound y' hy'
    have hy : y' = y := hfun x y' t' y t ht' ht
    simpa only [hy] using hy'

theorem exists_sigma_formula_program {p : ℕ} (φ : OracleFormula (p + 3))
    (hφ : φ.IsSigma0) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M)
        (_hfun : ∀ x y t y' t' : M,
          OracleHolds φ (Fin.append params ![x, y, t]) Z →
          OracleHolds φ (Fin.append params ![x, y', t']) Z → y = y') (x y : M),
        Computes Z (C.eval params) x y ↔
          ∃ t : M, OracleHolds φ (Fin.append params ![x, y, t]) Z :=
  exists_sigma_graph_program (UniformOraclePredicate.of_formula φ hφ)

theorem exists_primrec_sigma_formula_program {p : ℕ} (φ : OracleFormula (p + 3))
    (hφ : φ.IsSigma0) :
    ∃ C : UniformBoundedFunction.{0} p,
      Primrec (fun params : Fin p → ℕ ↦ C.eval params) ∧
      ∀ {M : Type} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M)
        (_hfun : ∀ x y t y' t' : M,
          OracleHolds φ (Fin.append params ![x, y, t]) Z →
          OracleHolds φ (Fin.append params ![x, y', t']) Z → y = y') (x y : M),
        Computes Z (C.eval params) x y ↔
          ∃ t : M, OracleHolds φ (Fin.append params ![x, y, t]) Z := by
  obtain ⟨C, hC⟩ := exists_sigma_formula_program.{0} φ hφ
  exact ⟨C, C.primrec_eval, hC⟩

end Pigeonhole_Principle.OracleProgram
