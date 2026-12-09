module

public import Pigeonhole_Principle.SeparatorDefinitions
public import Pigeonhole_Principle.UniformSigmaSubstitution

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith

universe u

noncomputable def universalSeparatorArguments : Fin 3 → UniformBoundedFunction.{u} 4 :=
  ![.var 3, .pair (.var 0) (.pair (.var 1) (.var 2)), .const 0]

theorem exists_universalSeparatorFormula :
    ∃ φ : FOFormula 4, φ.IsSigma 2 ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (u a j z : M),
        FOHolds φ ![u, a, j, z] ↔ UniversalGraph (mPair u (mPair a j)) 0 z := by
  obtain ⟨φ, hφ, heq⟩ := exists_uniform_sigma_function_comp.{u}
    universalGraphFormula universalGraphFormula_sigma2 universalSeparatorArguments
  refine ⟨φ, hφ, fun M _ hI0 u a j z ↦ ?_⟩
  rw [heq M hI0]
  have he : (fun i ↦ (universalSeparatorArguments.{u} i).eval ![u, a, j, z]) =
      ![z, mPair u (mPair a j), 0] := by ext i; fin_cases i <;> rfl
  rw [he, universalGraphFormula_iff hI0]

noncomputable def universalSeparatorFormula : FOFormula 4 :=
  exists_universalSeparatorFormula.{u}.choose

theorem universalSeparatorFormula_sigma2 : universalSeparatorFormula.{u}.IsSigma 2 :=
  exists_universalSeparatorFormula.{u}.choose_spec.1

theorem universalSeparatorFormula_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (u a j z : M) :
    FOHolds universalSeparatorFormula.{u} ![u, a, j, z] ↔
      UniversalGraph (mPair u (mPair a j)) 0 z :=
  exists_universalSeparatorFormula.{u}.choose_spec.2 M hI0 u a j z

noncomputable def separatorDecodeArguments : Fin 4 → UniformBoundedFunction.{u} 3 :=
  ![(UniformBoundedFunction.var 1).unpairLeft,
    (UniformBoundedFunction.var 1).unpairRight.unpairLeft,
    (UniformBoundedFunction.var 1).unpairRight.unpairRight, .var 0]

theorem exists_universalSeparator_compiler (φ : FOFormula 4) (hφ : φ.IsSigma 2) :
    ∃ C : UniformBoundedFunction.{u} 1,
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M) (z u a j : M),
        FOHolds φ ![u, a, j, z] ↔
          FOHolds universalSeparatorFormula.{u} ![u, a, j, C.eval ![z]] := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_sigma_function_comp.{u}
    φ hφ separatorDecodeArguments
  obtain ⟨χ', hχ', hχ'iff⟩ := exists_isSigma_and_sigma0.{u} hχ
    (.eq (.var 2) .zero) (.eq _ _)
  obtain ⟨C, hC⟩ := exists_universalGraph_compiler.{u} (p := 1) χ' hχ'
  refine ⟨C, fun M _ hI z u a j ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  rw [universalSeparatorFormula_iff hI0, ← hC hI ![z] (mPair u (mPair a j)) 0]
  simp only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
  change _ ↔ FOHolds χ' ![z, mPair u (mPair a j), 0]
  change _ ↔ χ'.Holds _ (emptySetAssignment M)
  rw [hχ'iff M]
  change _ ↔ FOHolds χ ![z, mPair u (mPair a j), 0] ∧ (0 : M) = 0
  rw [hχiff M hI0]
  have he : (fun i ↦ (separatorDecodeArguments.{u} i).eval ![z, mPair u (mPair a j), 0]) =
      ![u, a, j, z] := by
    ext i
    fin_cases i <;> simp [separatorDecodeArguments, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  rw [he]
  exact ⟨fun h ↦ ⟨h, rfl⟩, And.left⟩

theorem universalSeparator_implies_separator {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (φ : FOFormula 4) (hφ : φ.IsSigma 2)
    (hS : Sep universalSeparatorFormula.{u} M) : Sep φ M := by
  obtain ⟨C, hC⟩ := exists_universalSeparator_compiler.{u} φ hφ
  intro z ⟨hsafe, hcof⟩
  exact hS (C.eval ![z])
    ⟨(safe_iff_of_graph_iff (hC M hI z)).mp hsafe,
      (cofTot_iff_of_graph_iff (hC M hI z)).mp hcof⟩

theorem universalSeparator_iff_allSeparators {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) :
    Sep universalSeparatorFormula.{u} M ↔ ModelsSeparators M :=
  ⟨fun h φ hφ ↦ universalSeparator_implies_separator hI φ hφ h,
    fun h ↦ h universalSeparatorFormula universalSeparatorFormula_sigma2⟩

end Pigeonhole_Principle.Randomness
