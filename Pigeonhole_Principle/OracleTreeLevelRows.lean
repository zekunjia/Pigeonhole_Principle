module

public import Pigeonhole_Principle.OracleHigherClosure
public import Pigeonhole_Principle.TreeLevelCounting

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem exists_sigma_tree_level_rows (hI : ModelsOracleISigma 1 M Z)
    {T : M → M → Prop}
    (hT : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ T (v 0) (v 1))) (D L : M) :
    ∃ J : M → M, Delta0Function (fun v : Fin 1 → M ↦ J (v 0)) ∧
      ∀ d < D, BinaryTree.IsLevelMask (T d) L (J d) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hp : OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ T (mUnpair1 (v 0)) (mUnpair2 (v 0))) :=
    (OracleSigmaDefinable.comp hT ![fun v : Fin 1 → M ↦ mUnpair1 (v 0),
      fun v ↦ mUnpair2 (v 0)] (by
        intro j
        fin_cases j
        · exact .unpairLeft hI0 (.var 0)
        · exact .unpairRight hI0 (.var 0))).congr (fun _ ↦ Iff.rfl)
  let S := pairIndexBound (L + exp2 L)
  obtain ⟨A, _hA, hAs⟩ := hp.exists_bitmask hI (pairIndexBound (D + S))
  have hrow : Delta0Definable (fun v : Fin 2 → M ↦ bitM A (mPair (v 0) (mk L (v 1))) = 1) :=
    (Delta0Function.bit hI0 (.const A)
      (.pair hI0 (.var 0) (.pair hI0 (.const L) (.var 1)))).eq (.const 1)
  obtain ⟨J, hJ, hJb, hJs⟩ := hrow.exists_bitmask_function hI0 (exp2 L)
  refine ⟨fun d ↦ J ![d], hJ.congr (fun v ↦ congrArg J (by funext j; fin_cases j; rfl)), ?_⟩
  intro d hd
  refine ⟨hJb ![d], fun x hx ↦ ?_⟩
  have hs : mk L x < S :=
    mPair_lt_pairIndexBound hI0 le_self_add (le_trans hx.le le_add_self)
  have hpair : mPair d (mk L x) < pairIndexBound (D + S) :=
    mPair_lt_pairIndexBound hI0 (le_trans hd.le le_self_add) (le_trans hs.le le_add_self)
  have he := hAs (mPair d (mk L x)) hpair
  change bitM A (mPair d (mk L x)) = 1 ↔
    T (mUnpair1 (mPair d (mk L x))) (mUnpair2 (mPair d (mk L x))) at he
  rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0] at he
  exact (hJs ![d] x hx).trans he

end Pigeonhole_Principle
