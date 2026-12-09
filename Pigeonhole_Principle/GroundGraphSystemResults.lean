module

public import Pigeonhole_Principle.GroundGraphSystemExtensions
public import Pigeonhole_Principle.GroundModelResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith GroundInjection GroundGraphSystem

theorem exists_total_nonconcentrated_graph_system (n : ℕ) (hn : 0 < n) :
    ∃ (M : Type) (arith : ExpArith M),
      let _ : ExpArith M := arith
      Countable M ∧ ModelsFirstOrderISigma n M ∧
        ∃ (d : M) (γ : FOFormula 4) (hγ : γ.IsPi n) (hM0 : ModelsISigma 0 M ∅),
          (∀ k : ℕ, (k : M) < d) ∧ IsInjectionInto (MatrixGraph γ d) d ∧
          let S := graphSystem γ hγ hM0 d
          S.Total ∧ (∀ W D : M, S.IsStage W D → cardMask (2 * d) D ≤ d) ∧
            ¬ S.UnitHalf ∧ ¬ S.HalfConcentrated ∧ ¬ S.Concentrated ∧ ¬ S.RowConcentrated ∧
            ∀ (N : Type) (arithN : ExpArith N),
              let _ : ExpArith N := arithN
              ∀ (e : M → N), IsSigmaElementary (n + 1) e →
                ModelsFirstOrderISigma n N → ModelsWPHP (n + 1) N →
                  ∃ x : N, x < 2 * e d ∧
                    (∀ q : N, ¬ (mUnpair1 q < e d ∧
                      FOHolds γ ![e d, x, mUnpair1 q, mUnpair2 q])) ∧
                    x ∉ Set.range e := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    obtain ⟨M, arith, hM⟩ := exists_countable_model_with_definable_bounded_injection (n + 1) hn
    let _ : ExpArith M := arith
    obtain ⟨hCount, hI, d, hd, γ, hγ, hG⟩ := hM
    have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    have hdpos : 0 < d := by simpa only [Nat.cast_zero] using hd 0
    refine ⟨M, arith, hCount, hI, d, γ, hγ, hM0, hd, hG,
      total γ hγ hM0 hG, fun _ _ hD ↦ stage_card_le γ hγ hI hM0 hG hD,
      not_unitHalf γ hγ hI hM0 hdpos hG,
      not_halfConcentrated γ hγ hI hM0 hdpos hG,
      not_concentrated γ hγ hI hM0 hdpos hG,
      not_rowConcentrated γ hγ hI hM0 hdpos hG, ?_⟩
    intro N arithN
    let _ : ExpArith N := arithN
    dsimp only
    intro e he hN hW
    exact new_missing_witness γ hγ hI hN hM0 he hW hdpos hG

end Pigeonhole_Principle
