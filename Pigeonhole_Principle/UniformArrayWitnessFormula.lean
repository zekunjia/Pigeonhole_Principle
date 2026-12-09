module

public import Pigeonhole_Principle.UniformPairProductFormulas
public import Pigeonhole_Principle.UniformBoundedHigher
public import Pigeonhole_Principle.RobustArrays

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_arrayWitnessListFormula {n : ℕ} (Φ : FOFormula 3) (hΦ : Φ.IsPi n) :
    ∃ ψ : FOFormula 6, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (p h L W A Z : M),
        FOHolds ψ ![p, h, L, W, A, Z] ↔ ArrayWitnessList Φ p h L W A Z := by
  let F : Fin 3 → UniformBoundedFunction.{u} 7 :=
    ![.rowAt (.var 5) (.var 6), .rowAt (.var 4) (.var 6), .var 0]
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_pi_function_comp.{u} Φ hΦ F
  let G : UniformBoundedPredicate.{u} 7 := PairProductSyntax.selectedPairProduct.comp
    ![.var 1, .var 2, .var 3, .var 6]
  obtain ⟨θ, hθ, hθiff⟩ := exists_isPi_imp_sigma0.{u} hχ G.formula G.delta0
  let B : UniformBoundedFunction.{u} 6 := PairProductSyntax.productBound (.var 1) (.var 2)
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_boundedAll_lt.{u} B.bound hθ
  refine ⟨ψ, hψ, fun M _ hI0 p h L W A Z ↦ ?_⟩
  have hg (π : M) : FOHolds G.formula (Fin.snoc ![p, h, L, W, A, Z] π) ↔
      SelectedPairProduct h L W π := by
    rw [G.holds_iff hI0]
    change PairProductSyntax.selectedPairProduct.eval
      (fun i ↦ (![UniformBoundedFunction.var 1, .var 2, .var 3, .var 6] i).eval
        (Fin.snoc ![p, h, L, W, A, Z] π)) ↔ _
    have hv : (fun i ↦ (![UniformBoundedFunction.var 1, .var 2, .var 3, .var 6] i).eval
        (Fin.snoc ![p, h, L, W, A, Z] π)) = ![h, L, W, π] := by
      ext i
      fin_cases i <;> rfl
    rw [hv, ← PairProductSyntax.selectedPairProduct.holds_iff hI0]
    exact PairProductSyntax.selectedPairProduct_iff hI0 h L W π
  have hc (π : M) : FOHolds χ (Fin.snoc ![p, h, L, W, A, Z] π) ↔
      FOHolds Φ ![rowAt Z π, rowAt A π, p] := by
    rw [hχiff M hI0]
    apply Iff.of_eq
    congr 1
    ext i
    fin_cases i <;> rfl
  have ht (π : M) : FOHolds θ (Fin.snoc ![p, h, L, W, A, Z] π) ↔
      SelectedPairProduct h L W π → FOHolds Φ ![rowAt Z π, rowAt A π, p] := by
    have hh := hθiff M (Fin.snoc ![p, h, L, W, A, Z] π) (emptySetAssignment M)
    change FOHolds θ _ ↔ FOHolds G.formula _ → FOHolds χ _ at hh
    exact hh.trans (imp_congr (hg π) (hc π))
  have hb : pairProductBound h L < B.bound.eval ![p, h, L, W, A, Z] := by
    simpa [B] using B.lt_bound hI0 ![p, h, L, W, A, Z]
  have hh := hψiff M ![p, h, L, W, A, Z] (emptySetAssignment M)
  change FOHolds ψ _ ↔ ∀ π < B.bound.eval _, FOHolds θ _ at hh
  rw [hh]
  simp_rw [ht]
  exact ⟨fun H π hp ↦ H π (lt_trans hp.1.1 hb) hp, fun H π _hp ↦ H π⟩

end Pigeonhole_Principle
