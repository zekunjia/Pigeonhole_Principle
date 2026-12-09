module

public import Pigeonhole_Principle.OracleMultitapeCertificates
public import Pigeonhole_Principle.UniversalGraphSentence

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

def UniversalGraph {M : Type u} [ExpArith M] (r : ℕ) (x a p : M) : Prop :=
  ∃ w : M, Cert r p ∅ (mPair x a) BinaryString.empty w

noncomputable def universalGraphMatrix (r : ℕ) : UniformBoundedPredicate.{u} 5 :=
  ((UniformBoundedPredicate.of_formula (rejectionFormula.{u} r).eraseSets
    (rejectionFormula_delta0 r).eraseSets).comp Randomness.universalGraphInputs).not

noncomputable def universalGraphFormula (r : ℕ) : FOFormula 3 :=
  (universalGraphMatrix.{u} r).formula.all.ex

theorem universalGraphFormula_sigma2 (r : ℕ) : (universalGraphFormula.{u} r).IsSigma 2 :=
  .ex_all_isSigma0 (universalGraphMatrix r).delta0

theorem universalGraphFormula_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (p x a : M) :
    FOHolds (universalGraphFormula.{u} r) ![p, x, a] ↔ UniversalGraph r x a p := by
  simp only [universalGraphFormula, FOHolds, L2Formula.holds_ex, L2Formula.holds_all]
  change (∃ w : M, ∀ v : M, FOHolds (universalGraphMatrix r).formula
    (Fin.snoc (Fin.snoc ![p, x, a] w) v)) ↔ _
  refine exists_congr fun w ↦ forall_congr' fun v ↦ ?_
  rw [(universalGraphMatrix r).holds_iff hI0]
  rw [universalGraphMatrix, UniformBoundedPredicate.eval_not,
    UniformBoundedPredicate.eval_comp, Randomness.eval_universalGraphInputs]
  change (¬ FOHolds (rejectionFormula.{u} r).eraseSets _) ↔ _
  rw [L2Formula.holds_eraseSets]
  apply not_congr
  apply (rejectionFormula.{u} r).holds_congr
  · intro j
    fin_cases j <;> rfl
  · intro j
    fin_cases j
    rfl

theorem universalGraph_compileToArithmetic_iff {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (r : ℕ) (p x a : M) :
    Randomness.UniversalGraph x a (compileToArithmetic r p) ↔ UniversalGraph r x a p :=
  exists_congr fun w ↦ cert_compileToArithmetic_iff (oracleISigma_empty_of_firstOrder hI) r p _ _ w

theorem universalGraph_compileFromArithmetic_iff {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (p x a : M) :
    UniversalGraph arithmeticTapeCount.{u} x a (compileFromArithmetic p) ↔
      Randomness.UniversalGraph x a p :=
  exists_congr fun w ↦ cert_compileFromArithmetic_iff (oracleISigma_empty_of_firstOrder hI) p _ _ w

theorem exists_universalGraph_compiler {p : ℕ} (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma 2) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M)
        (params : Fin p → M) (x a : M),
        FOHolds θ (Fin.snoc (Fin.snoc params x) a) ↔
          UniversalGraph arithmeticTapeCount.{u} x a (C.eval params) := by
  obtain ⟨C, hC⟩ := Randomness.exists_universalGraph_compiler.{u} θ hθ
  refine ⟨fromArithmeticCompiler.comp ![C], ?_⟩
  intro M _ hI params x a
  have he : (fromArithmeticCompiler.comp ![C]).eval params = compileFromArithmetic (C.eval params) := by
    rw [UniformBoundedFunction.eval_comp, compileFromArithmetic]
    congr 1
    funext j
    fin_cases j
    rfl
  rw [he, universalGraph_compileFromArithmetic_iff hI]
  exact hC hI params x a

theorem exists_primitiveRecursive_universalGraph_compiler {p : ℕ}
    (θ : FOFormula (p + 2)) (hθ : θ.IsSigma 2) :
    ∃ C : UniformBoundedFunction.{0} p, Primrec (C.eval (M := ℕ)) ∧
      ∀ {M : Type} [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M)
        (params : Fin p → M) (x a : M),
        FOHolds θ (Fin.snoc (Fin.snoc params x) a) ↔
          UniversalGraph arithmeticTapeCount.{0} x a (C.eval params) := by
  obtain ⟨C, hC⟩ := exists_universalGraph_compiler.{0} θ hθ
  exact ⟨C, C.primrec_eval, hC⟩

noncomputable def gammaSentence : FOFormula 0 :=
  Randomness.GammaSyntax.sentence (universalGraphFormula.{u} arithmeticTapeCount.{u})

theorem gammaSentence_iff_gphp {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) :
    FOHolds gammaSentence.{u} (Fin.elim0 : Fin 0 → M) ↔ ModelsGPHP 2 M := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  rw [gammaSentence, Randomness.GammaSyntax.sentence_iff]
  constructor
  · intro hG p θ hθ c
    obtain ⟨C, hC⟩ := exists_universalGraph_compiler.{u} θ hθ
    obtain ⟨y, hy⟩ := hG c
    refine ⟨y, fun params hinj ↦ hy (C.eval params) ?_⟩
    have heq (x a : M) : FOHolds θ (Fin.snoc (Fin.snoc params x) a) ↔
        FOHolds (universalGraphFormula.{u} arithmeticTapeCount.{u})
          (Fin.snoc (Fin.snoc ![C.eval params] x) a) := by
      have hv : Fin.snoc (Fin.snoc ![C.eval params] x) a = ![C.eval params, x, a] := by
        funext j
        fin_cases j <;> rfl
      rw [hv]
      exact (hC hI params x a).trans (universalGraphFormula_iff hI0 _ _ _ _).symm
    refine ⟨fun x hx ↦ ?_, fun x hx x' hx' a ha a' ha' hxa hx'a' ↦ ?_⟩
    · obtain ⟨a, ha, hxa⟩ := hinj.1 x hx
      exact ⟨a, ha, (heq x a).mp hxa⟩
    · exact hinj.2 x hx x' hx' a ha a' ha' ((heq x a).mpr hxa) ((heq x' a').mpr hx'a')
  · intro hG c
    obtain ⟨y, hy⟩ := hG (universalGraphFormula.{u} arithmeticTapeCount.{u})
      (universalGraphFormula_sigma2 _) c
    exact ⟨y, fun p ↦ hy ![p]⟩

theorem gammaSentence_iff_arithmetic {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) :
    FOHolds gammaSentence.{u} (Fin.elim0 : Fin 0 → M) ↔
      FOHolds Randomness.gammaSentence.{u} (Fin.elim0 : Fin 0 → M) :=
  (gammaSentence_iff_gphp hI).trans (Randomness.gammaSentence_iff_gphp hI).symm

end Pigeonhole_Principle.OracleMultitape
