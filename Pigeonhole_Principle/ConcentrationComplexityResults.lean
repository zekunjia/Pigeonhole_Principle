module

public import Pigeonhole_Principle.CertifiedTableResults
public import Pigeonhole_Principle.TableConcentrationFormulas
public import Pigeonhole_Principle.TableConcentrationEquivalence
public import Pigeonhole_Principle.IndividualConcentrationResults

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem concentration_complexity {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (k : ℕ) :
    ∃ ψ : FOFormula (p + 6), ψ.IsSigma (n + 2) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A : M) (_hA : A < exp2 a) (K c L d : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc v a) A) K) c) L) d) ↔
          ∃ W H J e : M,
            (H < exp2 a ∧ ∀ x < a, bitM H x = 1 ↔ bitM A x = 1 ∧
              ¬ ∃ z < W, FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ∧
            CodedRowSum a H K c J e ∧
            (k : M) * seqAt J e a < seqAt L d a := by
  obtain ⟨α, hα, hneg⟩ := exists_uniform_negative_matrix.{u} ρ hρ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_tableRowConcentration_formula.{u} ρ α hρ hα k
  refine ⟨ψ, hψ, fun M _ hI v a A hA K c L d ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, a, A, hA⟩
  exact (hψiff M hI v a A K c L d).trans
    (S.tableRowConcentration_iff hI α hα
      (fun x z ↦ hneg M hI0 (Fin.snoc (Fin.snoc v x) z)) k K c L d)

theorem half_concentration_complexity {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    ∃ ψ : FOFormula (p + 2), ψ.IsPi (n + 3) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A : M) (hA : A < exp2 a),
        let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, a, A, hA⟩
        (FOHolds ψ (Fin.snoc (Fin.snoc v a) A) ↔ S.RowHalfConcentrated) ∧
        (FOHolds ψ (Fin.snoc (Fin.snoc v a) A) ↔ S.HalfConcentrated) := by
  obtain ⟨α, hα, hneg⟩ := exists_uniform_negative_matrix.{u} ρ hρ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_tableRowHalfConcentrated_formula.{u} ρ α hρ hα
  refine ⟨ψ, hψ, fun M _ hI v a A hA ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, a, A, hA⟩
  have hn : ∀ x z : M, (¬ S.Rel x z) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc S.values x) z) t) :=
    fun x z ↦ hneg M hI0 (Fin.snoc (Fin.snoc v x) z)
  exact ⟨(hψiff M hI v a A).trans (S.tableRowHalfConcentrated_iff hI α hα hn),
    (hψiff M hI v a A).trans (S.tableRowHalfConcentrated_iff_halfConcentrated hI α hα hn)⟩

theorem full_concentration_complexity {n p : ℕ}
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    ∃ ψ : FOFormula (p + 2), ψ.IsPi (n + 3) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A : M) (hA : A < exp2 a),
        let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, a, A, hA⟩
        FOHolds ψ (Fin.snoc (Fin.snoc v a) A) ↔ S.RowConcentrated := by
  obtain ⟨ψ, hψ, hψiff⟩ := half_concentration_complexity.{u} ρ hρ
  refine ⟨ψ, hψ, fun M _ hI v a A hA ↦ ?_⟩
  let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, a, A, hA⟩
  exact (hψiff M hI v a A hA).1.trans (S.rowHalfConcentrated_iff_rowConcentrated hI)

end Pigeonhole_Principle
