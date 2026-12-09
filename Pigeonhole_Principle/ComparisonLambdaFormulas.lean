module

public import Pigeonhole_Principle.ComparisonCutoffFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace ComparisonFormula

theorem exists_lambdaFormula {n p m : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (σ : Fin p → L2Term m) (ts tx ty tB : L2Term m) :
    ∃ ψ : FOFormula m, ψ.IsSigma (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M) (v : Fin m → M),
        FOHolds ψ v ↔ RawLambda ρ (fun j ↦ (σ j).eval v)
          (ts.eval v) (tx.eval v) (ty.eval v) (tB.eval v) := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_cutoffFormula.{u} ρ hρ
    (fun j ↦ (σ j).lift.lift) tB.lift.lift (.var (Fin.last (m + 1))) ty.lift.lift
  obtain ⟨χ', hχ', hχ'iff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{u} hχ
  let less : FOFormula (m + 2) :=
    .lt (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))
  obtain ⟨η, hη, hηiff⟩ := exists_isPi_imp_sigma0.{u} hχ' less.not (.not (.lt _ _))
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_isPi_boundedAll_lt.{u} ts.lift hη
  obtain ⟨κ, hκ, hκiff⟩ := exists_cutoffFormula.{u} ρ hρ
    (fun j ↦ (σ j).lift) tB.lift (.var (Fin.last m)) tx.lift
  obtain ⟨δ, hδ, hδiff⟩ := exists_isSigma_and.{u}
    (isSigma_mono (Nat.le_succ n) hκ) (L2Formula.IsSigma.of_isPi hθ)
  obtain ⟨ε, hε, hεiff⟩ := exists_isSigma_and_sigma0.{u} hδ
    (.lt (.var (Fin.last m)) ts.lift) (.lt _ _)
  refine ⟨ε.ex, hε.ex, fun M _ hI v ↦ ?_⟩
  change ε.ex.Holds v (emptySetAssignment M) ↔ _
  rw [L2Formula.holds_ex]
  simp_rw [hεiff M, hδiff M]
  simp only [L2Formula.holds_lt, L2Term.eval_var, L2Term.eval_lift, Fin.snoc_last]
  change (∃ a : M, (FOHolds κ (Fin.snoc v a) ∧ FOHolds θ (Fin.snoc v a)) ∧
    a < ts.eval v) ↔ _
  simp_rw [hκiff M hI]
  simp only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  change (∃ a : M, (RawCutoff ρ (fun j ↦ (σ j).eval v) (tB.eval v) a (tx.eval v) ∧
    θ.Holds (Fin.snoc v a) (emptySetAssignment M)) ∧ a < ts.eval v) ↔ _
  simp_rw [hθiff M, hηiff M, hχ'iff M]
  simp only [less, L2Formula.holds_not, L2Formula.holds_lt,
    L2Term.eval_var, L2Term.eval_lift, Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ a : M, (RawCutoff ρ (fun j ↦ (σ j).eval v) (tB.eval v) a (tx.eval v) ∧
    ∀ b < ts.eval v, ¬ a < b → ¬ FOHolds χ (Fin.snoc (Fin.snoc v a) b)) ∧
      a < ts.eval v) ↔ _
  simp_rw [hχiff M hI]
  simp only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  unfold RawLambda
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, has⟩
    exact ⟨a, has, ha, fun b hbs hcut ↦ by
      by_contra hn
      exact hb b hbs hn hcut⟩
  · rintro ⟨a, has, ha, hb⟩
    exact ⟨a, ⟨ha, fun b hbs hn hcut ↦ hn (hb b hbs hcut)⟩, has⟩

end ComparisonFormula

end Pigeonhole_Principle
