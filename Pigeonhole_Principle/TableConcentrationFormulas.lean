module

public import Pigeonhole_Principle.CertifiedTableFormulas
public import Pigeonhole_Principle.TableArithmeticFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_tableRowConcentration_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (hρ : ρ.IsPi (n + 1)) (hα : α.IsPi n) (k : ℕ) :
    ∃ ψ : FOFormula (p + 6), ψ.IsSigma (n + 2) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A K c L d : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc v a) A) K) c) L) d) ↔
          TableRowConcentration ρ α k v a A K c L d := by
  obtain ⟨φ, hφ, hφiff⟩ := exists_certifiedTable_formula.{u} ρ α hρ hα
  let ren : Fin (p + 5) → Fin (p + 12) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin (p + 2) ↦
      i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 6)).castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 7)).castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 8)).castSucc.castSucc.castSucc
  let ta : L2Term (p + 12) := .var (Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tA : L2Term (p + 12) := .var (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tK : L2Term (p + 12) := .var (Fin.last (p + 2)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tc : L2Term (p + 12) := .var (Fin.last (p + 3)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tL : L2Term (p + 12) := .var (Fin.last (p + 4)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let td : L2Term (p + 12) := .var (Fin.last (p + 5)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tW : L2Term (p + 12) := .var (Fin.last (p + 6)).castSucc.castSucc.castSucc.castSucc.castSucc
  let tT : L2Term (p + 12) := .var (Fin.last (p + 7)).castSucc.castSucc.castSucc.castSucc
  let tH : L2Term (p + 12) := .var (Fin.last (p + 9)).castSucc.castSucc
  let tJ : L2Term (p + 12) := .var (Fin.last (p + 10)).castSucc
  let te : L2Term (p + 12) := .var (Fin.last (p + 11))
  let arithmetic : FOFormula (p + 12) := .and
    (tableRemainingFormula ta tA tW tT tH)
    (.and (codedRowSumFormula ta tH tK tc tJ te)
      (seqScaledLtFormula (.natLit k) tJ te ta tL td))
  have harithmetic : arithmetic.IsSigma0 := .and
    (isSigma0_tableRemainingFormula _ _ _ _ _)
    (.and (isSigma0_codedRowSumFormula _ _ _ _ _ _)
      (isSigma0_seqScaledLtFormula _ _ _ _ _ _))
  obtain ⟨θ, hθ, hθiff⟩ := exists_isPi_and_sigma0.{u}
    (hφ.renameVars ren) arithmetic harithmetic
  refine ⟨θ.ex.ex.ex.ex.ex.ex, (L2Formula.IsSigma.of_isPi hθ).ex.ex.ex.ex.ex.ex, ?_⟩
  intro M _ hI v a A K c L d
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have henv (W T C H J e : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) K) c) L) d)
        W) T) C) H) J) e ∘ ren =
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) W) T) C := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [ren]
    | cast i => cases i using Fin.lastCases with
      | last => simp [ren]
      | cast i => cases i using Fin.lastCases <;> simp [ren]
  change θ.ex.ex.ex.ex.ex.ex.Holds _ (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_ex]
  simp_rw [hθiff M]
  simp only [L2Formula.holds_renameVars, henv, arithmetic, L2Formula.holds_and,
    holds_tableRemainingFormula_iff hI0, holds_codedRowSumFormula_iff hI0,
    holds_seqScaledLtFormula_iff hI0, ta, tA, tK, tc, tL, td, tW, tT, tH, tJ, te,
    L2Term.eval_var, L2Term.eval_natLit, Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ W T C H J e, FOHolds φ _ ∧ _) ↔ _
  simp_rw [hφiff M hI]
  rfl

theorem exists_tableRowHalfConcentrated_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (hρ : ρ.IsPi (n + 1)) (hα : α.IsPi n) :
    ∃ ψ : FOFormula (p + 2), ψ.IsPi (n + 3) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A : M),
        FOHolds ψ (Fin.snoc (Fin.snoc v a) A) ↔
          TableRowHalfConcentrated ρ α v a A := by
  obtain ⟨φ, hφ, hφiff⟩ := exists_tableRowConcentration_formula.{u} ρ α hρ hα 2
  let ta : L2Term (p + 6) := .var (Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc
  let tA : L2Term (p + 6) := .var (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc
  let tK : L2Term (p + 6) := .var (Fin.last (p + 2)).castSucc.castSucc.castSucc
  let tc : L2Term (p + 6) := .var (Fin.last (p + 3)).castSucc.castSucc
  let tL : L2Term (p + 6) := .var (Fin.last (p + 4)).castSucc
  let td : L2Term (p + 6) := .var (Fin.last (p + 5))
  let guard : FOFormula (p + 6) := .and (.lt tc (.exp2 (.mul tK ta)))
    (.and (codedRowSumFormula ta tA tK tc tL td) (seqPositiveFormula tL td ta))
  have hguard : guard.IsSigma0 := .and (.lt _ _)
    (.and (isSigma0_codedRowSumFormula _ _ _ _ _ _) (isSigma0_seqPositiveFormula _ _ _))
  obtain ⟨θ, hθ, hθiff⟩ := exists_isSigma_imp_sigma0.{u} hφ guard hguard
  refine ⟨θ.all.all.all.all, (L2Formula.IsPi.of_isSigma hθ).all.all.all.all, ?_⟩
  intro M _ hI v a A
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  change θ.all.all.all.all.Holds _ (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_all]
  simp_rw [hθiff M]
  simp only [guard, L2Formula.holds_and, L2Formula.holds_lt,
    holds_codedRowSumFormula_iff hI0, holds_seqPositiveFormula_iff hI0,
    ta, tA, tK, tc, tL, td, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
    Fin.snoc_last, Fin.snoc_castSucc]
  change (∀ K c L d : M, _ → FOHolds φ _) ↔ _
  simp_rw [hφiff M hI]
  unfold TableRowHalfConcentrated
  constructor
  · intro h K c hc L d hd hpos
    exact h K c L d ⟨hc, hd, hpos⟩
  · intro h K c L d ⟨hc, hd, hpos⟩
    exact h K c hc L d hd hpos

end Pigeonhole_Principle
