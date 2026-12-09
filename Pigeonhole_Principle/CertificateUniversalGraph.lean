module

public import Pigeonhole_Principle.OracleCertificateCompiler
public import Pigeonhole_Principle.OracleEmptyInterpretation
public import Pigeonhole_Principle.UniversalFormulaNormalization
public import Pigeonhole_Principle.GeneralizedPigeonhole

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith

universe u

def UniversalGraph {M : Type u} [ExpArith M] (u a p : M) : Prop :=
  ∃ w : M, Cert p ∅ (mPair u a) BinaryString.empty w

noncomputable def universalGraphInputs : Fin 3 → UniformBoundedFunction.{u} 5 :=
  ![.var 0,
    .pair (.pair (.var 1) (.var 2))
      (.pair (.pair (.const 0) (.const 0))
        (.pair (.var 3) (.unpairLeft (.var 4)))),
    .unpairRight (.var 4)]

theorem eval_universalGraphInputs {M : Type u} [ExpArith M] (v : Fin 5 → M) :
    (fun j ↦ (universalGraphInputs j).eval v) =
      ![v 0, Certificate.input (mPair (v 1) (v 2)) BinaryString.empty (v 3)
        (mUnpair1 (v 4)), mUnpair2 (v 4)] := by
  funext j
  fin_cases j <;> rfl

noncomputable def universalGraphMatrix : UniformBoundedPredicate.{u} 5 :=
  ((UniformBoundedPredicate.of_formula OracleProgram.rejectionFormula.{u}.eraseSets
    OracleProgram.rejectionFormula_delta0.eraseSets).comp universalGraphInputs).not

noncomputable def universalGraphFormula : FOFormula 3 := universalGraphMatrix.{u}.formula.all.ex

theorem universalGraphFormula_sigma2 : universalGraphFormula.{u}.IsSigma 2 :=
  .ex_all_isSigma0 universalGraphMatrix.delta0

theorem universalGraphFormula_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (p x a : M) :
    FOHolds universalGraphFormula.{u} ![p, x, a] ↔ UniversalGraph x a p := by
  simp only [universalGraphFormula, FOHolds, L2Formula.holds_ex, L2Formula.holds_all]
  change (∃ w : M, ∀ v : M, FOHolds universalGraphMatrix.formula
    (Fin.snoc (Fin.snoc ![p, x, a] w) v)) ↔ _
  refine exists_congr fun w ↦ forall_congr' fun v ↦ ?_
  rw [universalGraphMatrix.holds_iff hI0]
  rw [universalGraphMatrix, UniformBoundedPredicate.eval_not,
    UniformBoundedPredicate.eval_comp, eval_universalGraphInputs]
  change (¬ FOHolds OracleProgram.rejectionFormula.{u}.eraseSets _) ↔ _
  rw [L2Formula.holds_eraseSets]
  apply not_congr
  apply OracleProgram.rejectionFormula.{u}.holds_congr
  · intro j
    fin_cases j <;> rfl
  · intro j
    fin_cases j
    rfl

noncomputable def universalMatrixInputs (p : ℕ) :
    Fin (p + 4) → UniformBoundedFunction.{u} (p + 4) :=
  Fin.append (fun j : Fin p ↦ UniformBoundedFunction.var (Fin.castAdd 4 j))
    ![(UniformBoundedFunction.var (Fin.natAdd p (0 : Fin 4))).unpairLeft,
      (UniformBoundedFunction.var (Fin.natAdd p (0 : Fin 4))).unpairRight,
      UniformBoundedFunction.var (Fin.natAdd p (2 : Fin 4)),
      UniformBoundedFunction.var (Fin.natAdd p (3 : Fin 4))]

theorem eval_universalMatrixInputs {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) {p : ℕ} (params : Fin p → M) (x a σ w s : M) :
    (fun j ↦ (universalMatrixInputs p j).eval (Fin.append params ![mPair x a, σ, w, s])) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params x) a) w) s := by
  have hv : Fin.append params ![x, a, w, s] =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params x) a) w) s := by
    have ht : ![x, a, w, s] = Fin.snoc (Fin.snoc (Fin.snoc ![x] a) w) s := by
      simp only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
    rw [ht, Fin.append_snoc, Fin.append_snoc, Fin.append_snoc,
      Fin.append_right_eq_snoc]
    rfl
  rw [← hv]
  funext j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp [universalMatrixInputs]
  · fin_cases k
    · simp [universalMatrixInputs, mUnpair1_mPair hI0]
    · simp [universalMatrixInputs, mUnpair2_mPair hI0]
    · simp [universalMatrixInputs]
    · simp [universalMatrixInputs]

theorem exists_universalGraph_compiler {p : ℕ} (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma 2) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M)
        (params : Fin p → M) (x a : M),
        FOHolds θ (Fin.snoc (Fin.snoc params x) a) ↔ UniversalGraph x a (C.eval params) := by
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_exists_forall_negative_matrix.{u} θ hθ
  let B : UniformOraclePredicate.{u} (p + 4) := .arithmetic
    ((UniformBoundedPredicate.of_formula ρ hρ).not.comp (universalMatrixInputs p))
  obtain ⟨C, hC⟩ := OracleProgram.exists_certificateCompiler B.formula B.delta0
  refine ⟨C, ?_⟩
  intro M _ hI params x a
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  rw [hρiff M hI0]
  refine exists_congr fun w ↦ ?_
  rw [Cert, hC ∅ (oracleISigma_empty_of_firstOrder hI)]
  apply forall_congr'
  intro s
  rw [B.holds_iff hI0]
  change _ ↔ ¬ FOHolds ρ (fun j ↦
    (universalMatrixInputs p j).eval (Fin.append params ![mPair x a, BinaryString.empty, w, s]))
  rw [eval_universalMatrixInputs hI0]

theorem exists_primitiveRecursive_universalGraph_compiler {p : ℕ}
    (θ : FOFormula (p + 2)) (hθ : θ.IsSigma 2) :
    ∃ C : UniformBoundedFunction.{0} p, Primrec (C.eval (M := ℕ)) ∧
      ∀ {M : Type} [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M)
        (params : Fin p → M) (x a : M),
        FOHolds θ (Fin.snoc (Fin.snoc params x) a) ↔ UniversalGraph x a (C.eval params) := by
  obtain ⟨C, hC⟩ := exists_universalGraph_compiler.{0} θ hθ
  exact ⟨C, C.primrec_eval, hC⟩

def Gamma (M : Type u) [ExpArith M] : Prop :=
  ∀ c : M, ∃ y : M, ∀ p : M, ¬ FormulaInjection universalGraphFormula.{u} ![p] y c

theorem gamma_iff_gphp {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) : Gamma M ↔ ModelsGPHP 2 M := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  constructor
  · intro hG p θ hθ c
    obtain ⟨C, hC⟩ := exists_universalGraph_compiler.{u} θ hθ
    obtain ⟨y, hy⟩ := hG c
    refine ⟨y, fun params hinj ↦ hy (C.eval params) ?_⟩
    have heq (x a : M) : FOHolds θ (Fin.snoc (Fin.snoc params x) a) ↔
        FOHolds universalGraphFormula (Fin.snoc (Fin.snoc ![C.eval params] x) a) := by
      have hv : Fin.snoc (Fin.snoc ![C.eval params] x) a = ![C.eval params, x, a] := by
        funext j
        fin_cases j <;> rfl
      rw [hv]
      exact (hC hI params x a).trans (universalGraphFormula_iff hI0 _ _ _).symm
    refine ⟨fun x hx ↦ ?_, fun x hx x' hx' a ha a' ha' hxa hx'a' ↦ ?_⟩
    · obtain ⟨a, ha, hxa⟩ := hinj.1 x hx
      exact ⟨a, ha, (heq x a).mp hxa⟩
    · exact hinj.2 x hx x' hx' a ha a' ha' ((heq x a).mpr hxa) ((heq x' a').mpr hx'a')
  · intro hG c
    obtain ⟨y, hy⟩ := hG universalGraphFormula universalGraphFormula_sigma2 c
    exact ⟨y, fun p ↦ hy ![p]⟩

end Pigeonhole_Principle.Randomness
