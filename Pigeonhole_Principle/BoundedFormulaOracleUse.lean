module

public import Pigeonhole_Principle.UniformOraclePredicates

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem boundedFormula_exists_oracleUse {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) :
    ∃ B : L2Term m,
      ∀ {M : Type u} [ExpArith M] (v : Fin m → M) (S T : Fin k → Set M),
        (∀ j x, x < B.eval v → (x ∈ S j ↔ x ∈ T j)) →
          (φ.Holds v S ↔ φ.Holds v T) := by
  induction hφ with
  | falsum => exact ⟨.zero, fun _ _ _ _ ↦ Iff.rfl⟩
  | eq s t => exact ⟨.zero, fun _ _ _ _ ↦ Iff.rfl⟩
  | le s t => exact ⟨.zero, fun _ _ _ _ ↦ Iff.rfl⟩
  | mem j t =>
    refine ⟨.add t .one, ?_⟩
    intro M _ v S T hST
    exact hST j (t.eval v) (ExpArith.lt_add_one _)
  | imp _ _ ihφ ihψ =>
    obtain ⟨B, hB⟩ := ihφ
    obtain ⟨C, hC⟩ := ihψ
    refine ⟨.add B C, ?_⟩
    intro M _ v S T hST
    exact imp_congr (hB v S T (fun j x hx ↦
      hST j x (hx.trans_le le_self_add)))
      (hC v S T (fun j x hx ↦ hST j x (hx.trans_le le_add_self)))
  | @bdAllLe m k b ψ _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B.subst (Fin.snoc L2Term.var b), ?_⟩
    intro M _ v S T hST
    simp only [L2Formula.holds_bdAllLe]
    refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
    apply hB (Fin.snoc v x) S T
    intro j y hy
    apply hST j y
    rw [L2Term.eval_subst]
    apply hy.trans_le
    apply term_eval_mono B
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hx
    | cast i => simp
  | @bdExLe m k b ψ _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B.subst (Fin.snoc L2Term.var b), ?_⟩
    intro M _ v S T hST
    simp only [L2Formula.holds_bdExLe]
    refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
    apply hB (Fin.snoc v x) S T
    intro j y hy
    apply hST j y
    rw [L2Term.eval_subst]
    apply hy.trans_le
    apply term_eval_mono B
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hx
    | cast i => simp

theorem UniformOraclePredicate.exists_oracleUse {r : ℕ}
    (P : UniformOraclePredicate.{u} r) :
    ∃ B : L2Term r,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (v : Fin r → M) (Z W : Set M),
        (∀ x < B.eval v, x ∈ Z ↔ x ∈ W) → (P.eval Z v ↔ P.eval W v) := by
  obtain ⟨B, hB⟩ := boundedFormula_exists_oracleUse.{u} P.delta0
  refine ⟨B, fun {M} _ hI0 v Z W hZW ↦ ?_⟩
  rw [← P.holds_iff hI0 Z v, ← P.holds_iff hI0 W v]
  apply hB v ![Z] ![W]
  intro j x hx
  fin_cases j
  exact hZW x hx

end Pigeonhole_Principle
