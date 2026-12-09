module

public import Pigeonhole_Principle.UniversalSeparator
public import Pigeonhole_Principle.CardinalityScheme

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith

universe u

noncomputable def boundedGraphArguments : Fin 3 → UniformBoundedFunction.{u} 4 :=
  ![(UniformBoundedFunction.var 3).unpairRight, .var 0, .var 1]

noncomputable def boundedGraphGuard : UniformBoundedPredicate.{u} 4 :=
  .lt (.var 1) (UniformBoundedFunction.var 3).unpairLeft

theorem exists_boundedGraphSeparator :
    ∃ φ : FOFormula 4, φ.IsSigma 2 ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (u a j z : M),
        FOHolds φ ![u, a, j, z] ↔
          a < mUnpair1 z ∧ UniversalGraph u a (mUnpair2 z) := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_sigma_function_comp.{u}
    universalGraphFormula universalGraphFormula_sigma2 boundedGraphArguments
  obtain ⟨φ, hφ, hφiff⟩ := exists_isSigma_and_sigma0.{u} hχ
    boundedGraphGuard.formula boundedGraphGuard.delta0
  refine ⟨φ, hφ, fun M _ hI0 u a j z ↦ ?_⟩
  change φ.Holds _ (emptySetAssignment M) ↔ _
  rw [hφiff M]
  change FOHolds χ ![u, a, j, z] ∧ FOHolds boundedGraphGuard.formula ![u, a, j, z] ↔ _
  rw [hχiff M hI0, boundedGraphGuard.holds_iff hI0]
  have he : (fun i ↦ (boundedGraphArguments.{u} i).eval ![u, a, j, z]) =
      ![mUnpair2 z, u, a] := by ext i; fin_cases i <;> rfl
  rw [he, universalGraphFormula_iff hI0]
  simp [boundedGraphGuard, and_comm]

theorem modelsCARD_of_separators {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (hSep : ModelsSeparators M) : ModelsCARD 2 M := by
  intro p θ hθ v b hinj
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨C, hC⟩ := exists_universalGraph_compiler.{u} θ hθ
  obtain ⟨φ, hφ, hφiff⟩ := exists_boundedGraphSeparator.{u}
  let z : M := mPair b (C.eval v)
  have hev (u a j : M) : FOHolds φ ![u, a, j, z] ↔
      a < b ∧ FOHolds θ (Fin.snoc (Fin.snoc v u) a) := by
    rw [hφiff M hI0]
    simp only [z, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact and_congr_right fun _ ↦ (hC hI v u a).symm
  have hSafe : Safe φ z := by
    intro j u _hu u' _hu' a _ha a' _ha' h h'
    obtain ⟨hab, hua⟩ := (hev u a j).mp h
    obtain ⟨ha'b, hu'a'⟩ := (hev u' a' j).mp h'
    exact hinj.2 u u' a hab a' ha'b hua hu'a'
  have hTot (j : M) (hbj : b ≤ j) : Tot φ j z := by
    intro u _hu
    obtain ⟨a, ha, hua⟩ := hinj.1 u
    exact ⟨a, lt_trans (lt_of_lt_of_le ha hbj) (lt_exp2 j), (hev u a j).mpr ⟨ha, hua⟩⟩
  exact hSep φ hφ z ⟨hSafe, fun i ↦ ⟨i + b, le_self_add, hTot (i + b) le_add_self⟩⟩

theorem modelsCARD_of_universalSeparator {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (hS : Sep universalSeparatorFormula.{u} M) :
    ModelsCARD 2 M :=
  modelsCARD_of_separators hI ((universalSeparator_iff_allSeparators hI).mp hS)

theorem universal_separator_iff_separators_and_cardinality_consequence {M : Type u} [ExpArith M] (hI : ModelsFirstOrderISigma 1 M) :
    (FOHolds (SeparatorSyntax.sentence universalSeparatorFormula.{u})
      (Fin.elim0 : Fin 0 → M) ↔ ModelsSeparators M) ∧
      (ModelsSeparators M → ModelsCARD 2 M) :=
  ⟨(SeparatorSyntax.sentence_iff _).trans (universalSeparator_iff_allSeparators hI),
    modelsCARD_of_separators hI⟩

end Pigeonhole_Principle.Randomness
