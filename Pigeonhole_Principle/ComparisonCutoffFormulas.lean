module

public import Pigeonhole_Principle.ComparisonPairFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace ComparisonFormula

theorem exists_cutoffFormula {n p m : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n)
    (σ : Fin p → L2Term m) (tB tx ty : L2Term m) :
    ∃ ψ : FOFormula m, ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M) (v : Fin m → M),
        FOHolds ψ v ↔ RawCutoff ρ (fun j ↦ (σ j).eval v)
          (tB.eval v) (tx.eval v) (ty.eval v) := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_symmetricPairMatrix.{u} ρ hρ
    (fun j ↦ (σ j).lift) tx.lift ty.lift (.var (Fin.last m))
  obtain ⟨η, hη, hηiff⟩ := exists_uniform_isPi_boundedEx_lt.{u} tB hχ
  obtain ⟨η', hη', hη'iff⟩ := exists_isPi_and_sigma0.{u} hη
    (.not (.eq tx ty)) (.not (.eq _ _))
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} hη'
  refine ⟨ψ, hψ, fun M _ hI v ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  change ψ.Holds v (emptySetAssignment M) ↔ _
  rw [hψiff M, hη'iff M]
  change (¬ (FOHolds η v ∧ ¬ tx.eval v = ty.eval v)) ↔ _
  rw [hηiff M hI v]
  simp_rw [hχiff M hI0]
  simp only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  unfold RawCutoff
  by_cases heq : tx.eval v = ty.eval v <;> simp [heq]

end ComparisonFormula

end Pigeonhole_Principle
