module

public import Pigeonhole_Principle.UniversalWitnessSystems
public import Pigeonhole_Principle.ConcentrationComplexityResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

def fullIntervalGuard (p : ℕ) : FOFormula (p + 2) :=
  .and (.lt .zero (.var (Fin.last p).castSucc))
    (.and (.lt (.var (Fin.last (p + 1))) (.exp2 (.var (Fin.last p).castSucc)))
      (.bdAllLt (.var (Fin.last p).castSucc)
        (bitMEqFormula (.var (Fin.last (p + 1)).castSucc)
          (.var (Fin.last (p + 2))) .one)))

theorem isSigma0_fullIntervalGuard (p : ℕ) : (fullIntervalGuard p).IsSigma0 :=
  .and (.lt _ _) (.and (.lt _ _) (.bdAllLt _ (isSigma0_bitMEqFormula _ _ _)))

theorem holds_fullIntervalGuard_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) {p : ℕ} (v : Fin p → M) (b A : M) :
    FOHolds (fullIntervalGuard p) (Fin.snoc (Fin.snoc v b) A) ↔
      0 < b ∧ A < exp2 b ∧ ∀ x < b, bitM A x = 1 := by
  simp only [fullIntervalGuard, FOHolds, L2Formula.holds_and,
    L2Formula.holds_lt, L2Formula.holds_bdAllLt, holds_bitMEqFormula_iff hI0,
    L2Term.eval_zero, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_one,
    Fin.snoc_last, Fin.snoc_castSucc]

theorem halfConcentratedOnAllIntervals_complexity {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    ∃ ψ : FOFormula p, ψ.IsPi (n + 3) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M),
        FOHolds ψ v ↔ HalfConcentratedOnAllIntervals ρ hρ v := by
  obtain ⟨φ, hφ, hφiff⟩ := half_concentration_complexity.{u} ρ hρ
  obtain ⟨θ, hθ, hθiff⟩ := exists_isPi_imp_sigma0.{u}
    hφ (fullIntervalGuard p) (isSigma0_fullIntervalGuard p)
  refine ⟨θ.all.all, hθ.all.all, fun M _ hI v ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  change θ.all.all.Holds v (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_all]
  simp_rw [hθiff M]
  change (∀ b A : M, FOHolds (fullIntervalGuard p) (Fin.snoc (Fin.snoc v b) A) →
    FOHolds φ (Fin.snoc (Fin.snoc v b) A)) ↔ _
  constructor
  · intro h b hb A hA hfull
    exact (hφiff M hI v b A hA).2.mp
      (h b A ((holds_fullIntervalGuard_iff hI0 v b A).mpr ⟨hb, hA, hfull⟩))
  · intro h b A hg
    obtain ⟨hb, hA, hfull⟩ := (holds_fullIntervalGuard_iff hI0 v b A).mp hg
    exact (hφiff M hI v b A hA).2.mpr (h b hb A hA hfull)

noncomputable def universalHCFormula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) : FOFormula p :=
  Classical.choose (halfConcentratedOnAllIntervals_complexity.{u} ρ hρ)

theorem universalHCFormula_isPi {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    (universalHCFormula.{u} ρ hρ).IsPi (n + 3) :=
  (Classical.choose_spec (halfConcentratedOnAllIntervals_complexity.{u} ρ hρ)).1

theorem universalHCFormula_iff {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (M : Type u) [ExpArith M] (hI : ModelsFirstOrderISigma (n + 1) M)
    (v : Fin p → M) :
    FOHolds (universalHCFormula.{u} ρ hρ) v ↔
      HalfConcentratedOnAllIntervals ρ hρ v :=
  (Classical.choose_spec (halfConcentratedOnAllIntervals_complexity.{u} ρ hρ)).2 M hI v

end Pigeonhole_Principle
