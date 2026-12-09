module

public import Pigeonhole_Principle.ForestUltrafilters
public import Pigeonhole_Principle.RandomTowerInjections

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock.PackedShape

open ExpArith CodedUltrapower Randomness

universe u

variable {M : Type u} [ExpArith M]

theorem injections_of_forest_requests (hI : ModelsFirstOrderISigma 1 M)
    (hI0 : ModelsISigma 0 M ∅) (p c : M) (K L : ℕ → M)
    (ground : ∀ r : M, ∃ a < c, ∃ w, GraphWitness p r a w)
    (inj : ∀ x x' a : M, a < c → UniversalGraph x a p → UniversalGraph x' a p → x = x')
    (cof : ∀ b : M, ∃ j, b ≤ exp2 (K j))
    (U : ∀ t, Ultrafilter (ForestIndex hI0 (c+1) K L t))
    (compat : ∀ t, (forestProjection hI0 (c+1) K L t).sourceUltrafilter (U (t+1)) = U t)
    (request : ∀ t j, j < t → ∀ f : M → M, Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) →
      (∀ x < (forest hI0 (c+1) K L t).size, f x < exp2 (K j)) →
      ∃ k, ∃ h : t ≤ k, ∃ r < (exp2 (K j))^4,
        {i | seqAt (K j) (forestTable hI0 (c+1) K L k j i.val) r =
          f (forestDown hI0 (c+1) K L h i).val} ∈ U k) :
    let T : CoherentTower M := ⟨fun t ↦ (forest hI0 (c+1) K L t).size,
      forestProjection hI0 (c+1) K L, U, compat⟩
    (∀ d : (T.chain hI0 hI).Limit, ∃ q,
      FormulaInjection universalGraphFormula.{u} ![q] d (T.original hI0 hI c)) ∧
      ¬ FOHolds gammaSentence.{u} (Fin.elim0 : Fin 0 → (T.chain hI0 hI).Limit) := by
  let T : CoherentTower M := ⟨fun t ↦ (forest hI0 (c+1) K L t).size,
    forestProjection hI0 (c+1) K L, U, compat⟩
  have hj (j : ℕ) : ∃ q, FormulaInjection universalGraphFormula.{u} ![q]
      (T.original hI0 hI (exp2 (K j))) (T.original hI0 hI c) := by
    apply T.injection_of_matched_requests hI0 hI p c ((exp2 (K j))^4) (exp2 (K j)) (K j)
      (exp2_pos _) (fun r _ ↦ ground r) inj (j+1)
      (fun t ↦ tableValue hI0 (c+1) K L t j) (fun t ↦ tableValue_definable ..)
    · intro s hjs i
      exact (forget_tableValue hI0 (c+1) K L s j hjs i.val).symm
    · intro t hjt f hf hfBound
      obtain ⟨k,h,r,hr,matchAt⟩ := request t j hjt f hf (fun i _ ↦ hfBound i)
      refine ⟨k,h,r,hr,Filter.mem_of_superset matchAt (fun i hi ↦ ?_)⟩
      exact hi.trans (congrArg f (T.down_value h i))
  choose q hq using hj
  exact ArithmeticChain.not_gamma_of_cofinal_injections (T.original hI0 hI c) _ q
    (T.original_cofinal_sequence hI0 hI (fun j ↦ exp2 (K j)) cof) hq

end Pigeonhole_Principle.RandomBlock.PackedShape
