module

public import Pigeonhole_Principle.OpenApproximationTruthMasks
public import Pigeonhole_Principle.UniformOraclePredicates

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith

universe u
variable {M : Type u} [ExpArith M]

noncomputable def tripleKey (x t u : M) : M := mPair (mPair x t) u

private noncomputable def readers (p : ℕ) :
    Fin (p+4) → UniformBoundedFunction.{u} (p+2) :=
  let e : UniformBoundedFunction (p+2) := .var (Fin.last p).castSucc
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (fun j : Fin p ↦ UniformBoundedFunction.var j.castSucc.castSucc)
    e.unpairLeft.unpairLeft) e.unpairLeft.unpairRight) e.unpairRight)
    (.var (Fin.last (p+1)))

set_option linter.unusedSimpArgs false in
private theorem readers_eval (h0 : ModelsISigma 0 M ∅) {p : ℕ}
    (v : Fin p → M) (x t u w : M) :
    (fun j ↦ (readers.{u} p j).eval (Fin.snoc (Fin.snoc v (tripleKey x t u)) w)) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) t) u) w := by
  funext j
  cases j using Fin.lastCases with
  | last => simp [readers]
  | cast j =>
    cases j using Fin.lastCases with
    | last => simp [readers,tripleKey,mUnpair2_mPair h0]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [readers,tripleKey,mUnpair1_mPair h0,mUnpair2_mPair h0]
      | cast j =>
        cases j using Fin.lastCases with
        | last => simp [readers,tripleKey,mUnpair1_mPair h0]
        | cast j => simp [readers]

theorem exists_packed_counterexample (h0 : ModelsISigma 0 M ∅) {p : ℕ}
    (φ : OracleFormula (p+2)) (hφ : φ.IsSigma 2) :
    ∃ θ : OracleFormula (p+2), θ.IsSigma0 ∧ ∀ (v : Fin p → M) (A : Set M) (x t : M),
      OracleHolds φ (Fin.snoc (Fin.snoc v x) t) A ↔ ∃ u : M, ¬ ∃ w : M,
        OracleHolds θ (Fin.snoc (Fin.snoc v (tripleKey x t u)) w) A := by
  obtain ⟨η,hη,he⟩ := exists_single_ex_of_sigma_succ h0 hφ
  obtain ⟨ψ,hψ,hn⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} hη
  obtain ⟨β,hβ,hb⟩ := exists_single_ex_of_sigma_succ h0 hψ
  let θ := (UniformOraclePredicate.of_formula.{u} β hβ).comp (readers p)
  refine ⟨θ.formula,θ.delta0,fun v A x t ↦ ?_⟩
  rw [OracleHolds, he]
  apply exists_congr
  intro u
  have neg := (hn M (Fin.snoc (Fin.snoc (Fin.snoc v x) t) u) ![A]).not
  simp only [not_not] at neg
  rw [← neg]
  rw [hb]
  apply not_congr
  apply exists_congr
  intro w
  rw [θ.holds_iff h0]
  change _ ↔ β.Holds _ _
  rw [readers_eval h0]

end Pigeonhole_Principle.HalfMeasureTrees
