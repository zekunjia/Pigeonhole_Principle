module

public import Pigeonhole_Principle.OrderedSequence
public import Pigeonhole_Principle.UniformSigmaSubstitution

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered

open ExpArith SeparatorDiagonal
universe u

theorem exists_occurrence_of_ordered (φ : FOFormula 1) (hφ : φ.IsSigma 2)
    (h : OrderedSequenceProperty.{u} φ) :
    ∃ occ : FOFormula 1, occ.IsSigma 2 ∧ UniversalSequenceProperty.{u} occ ∧
      ∀ {M : Type u} [ExpArith M] (_hi : ModelsFirstOrderISigma 1 M) (x : M),
        FOHolds occ ![x] ↔ ∃ i, FOHolds φ ![mPair i x] := by
  let F : Fin 1 → UniformBoundedFunction.{u} 2 := ![.pair (.var 1) (.var 0)]
  obtain ⟨ψ,hψ,he⟩ := exists_uniform_sigma_function_comp φ hφ F
  have corr {M : Type u} [ExpArith M] (hi : ModelsFirstOrderISigma 1 M) (x : M) :
      FOHolds ψ.ex ![x] ↔ ∃ i, FOHolds φ ![mPair i x] := by
    rw [FOHolds,L2Formula.holds_ex]
    apply exists_congr
    intro i
    have hv : (fun j ↦ (F j).eval (Fin.snoc ![x] i)) = ![mPair i x] := by
      ext j; fin_cases j; rfl
    exact (he M ((modelsFirstOrderISigma_iff 0 M).mp hi.zero) _).trans (hv ▸ Iff.rfl)
  refine ⟨ψ.ex,hψ.ex,?_,fun hi x ↦ corr hi x⟩
  intro M _ hM
  obtain ⟨s,graph,extend⟩ := h M hM
  refine ⟨s,fun x ↦ (corr (hM.isSigma 1) x).trans (exists_congr (fun i ↦ graph i x)),?_⟩
  intro t ht
  obtain ⟨N,alg,hN⟩ := extend t ht
  let _ : ExpArith N := alg
  obtain ⟨pa,f,elem,endf,g⟩ := hN
  exact ⟨N,alg,pa,f,elem,endf,fun x ↦ (corr (pa.isSigma 1) x).trans (exists_congr (fun i ↦ g i x))⟩

end Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered
