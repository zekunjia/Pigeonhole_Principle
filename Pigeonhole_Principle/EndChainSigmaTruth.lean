module

public import Pigeonhole_Principle.CountableChainLogic
public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace ArithmeticChain

variable {k : ℕ} (C : ArithmeticChain.{u} k)
variable (hI : ∀ i, ModelsFirstOrderISigma k (C.Model i))

include hI

theorem sigma_succ_transition {m : ℕ} {φ : FOFormula m}
    (hφ : φ.IsSigma (k + 1)) (i j : ℕ) (hij : i ≤ j)
    (v : Fin m → C.Model i) (hv : FOHolds φ v) :
    FOHolds φ (C.transition i j hij ∘ v) := by
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  have hI0 (t : ℕ) : ModelsISigma 0 (C.Model t) ∅ :=
    (modelsFirstOrderISigma_iff 0 _).mp (ModelsFirstOrderISigma.zero (hI t))
  obtain ⟨x, hx⟩ := (hθiff (C.Model i) (hI0 i) v (emptySetAssignment _)).mp hv
  apply (hθiff (C.Model j) (hI0 j) _ (emptySetAssignment _)).mpr
  refine ⟨C.transition i j hij x, ?_⟩
  simpa only [Fin.comp_snoc] using
    (IsSigmaElementary.pi (C.elementary i j hij) hθ (Fin.snoc v x)).mp hx

theorem sigma_succ_of_stage {m : ℕ} {φ : FOFormula m}
    (hφ : φ.IsSigma (k + 1)) (i : ℕ) (v : Fin m → C.Model i)
    (hv : FOHolds φ v) : FOHolds φ (C.of i ∘ v) := by
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  have hI0 : ModelsISigma 0 (C.Model i) ∅ :=
    (modelsFirstOrderISigma_iff 0 _).mp (ModelsFirstOrderISigma.zero (hI i))
  have hL0 : ModelsISigma 0 C.Limit ∅ :=
    (modelsFirstOrderISigma_iff 0 _).mp (ModelsFirstOrderISigma.zero (C.limit_modelsISigma le_rfl hI))
  obtain ⟨x, hx⟩ := (hθiff (C.Model i) hI0 v (emptySetAssignment _)).mp hv
  apply (hθiff C.Limit hL0 _ (emptySetAssignment _)).mpr
  refine ⟨C.of i x, ?_⟩
  simpa only [Fin.comp_snoc] using
    (C.absolute_hier hθ le_rfl i (Fin.snoc v x)).mp hx

theorem sigma_succ_iff_exists_stage {m : ℕ} {φ : FOFormula m}
    (hφ : φ.IsSigma (k + 1)) (i : ℕ) (v : Fin m → C.Model i) :
    FOHolds φ (C.of i ∘ v) ↔
      ∃ j, ∃ hij : i ≤ j, FOHolds φ (C.transition i j hij ∘ v) := by
  constructor
  · intro hv
    obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
    have hL0 : ModelsISigma 0 C.Limit ∅ :=
      (modelsFirstOrderISigma_iff 0 _).mp (ModelsFirstOrderISigma.zero (C.limit_modelsISigma le_rfl hI))
    obtain ⟨x, hx⟩ := (hθiff C.Limit hL0 _ (emptySetAssignment _)).mp hv
    obtain ⟨j, hij, y, rfl⟩ := C.exists_of_above i x
    refine ⟨j, hij, ?_⟩
    have hI0 : ModelsISigma 0 (C.Model j) ∅ :=
      (modelsFirstOrderISigma_iff 0 _).mp (ModelsFirstOrderISigma.zero (hI j))
    apply (hθiff (C.Model j) hI0 _ (emptySetAssignment _)).mpr
    refine ⟨y, (C.absolute_hier hθ le_rfl j
      (Fin.snoc (C.transition i j hij ∘ v) y)).mpr ?_⟩
    simpa only [Fin.comp_snoc, C.of_comp_transition] using hx
  · rintro ⟨j, hij, hj⟩
    have h := C.sigma_succ_of_stage hI hφ j (C.transition i j hij ∘ v) hj
    simpa only [C.of_comp_transition] using h

theorem sigma_succ_iff_eventually_stages {m : ℕ} {φ : FOFormula m}
    (hφ : φ.IsSigma (k + 1)) (i : ℕ) (v : Fin m → C.Model i) :
    FOHolds φ (C.of i ∘ v) ↔
      ∃ j, ∃ hij : i ≤ j, ∀ l (hjl : j ≤ l),
        FOHolds φ (C.transition i l (hij.trans hjl) ∘ v) := by
  rw [C.sigma_succ_iff_exists_stage hI hφ i v]
  constructor
  · rintro ⟨j, hij, hj⟩
    refine ⟨j, hij, fun l hjl ↦ ?_⟩
    have hl := C.sigma_succ_transition hI hφ j l hjl
      (C.transition i j hij ∘ v) hj
    have hcomp : C.transition j l hjl ∘ (C.transition i j hij ∘ v) =
        C.transition i l (hij.trans hjl) ∘ v := by
      funext a
      exact C.comp i j l hij hjl (v a)
    rwa [hcomp] at hl
  · rintro ⟨j, hij, hj⟩
    exact ⟨j, hij, hj j le_rfl⟩

omit hI in

theorem sigma_two_union (C : ArithmeticChain.{u} 1)
    (hI : ∀ i, ModelsFirstOrderISigma 1 (C.Model i))
    {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma 2)
    (i : ℕ) (v : Fin m → C.Model i) :
    ModelsFirstOrderISigma 1 C.Limit ∧
      (FOHolds φ (C.of i ∘ v) ↔
        ∃ j, ∃ hij : i ≤ j, FOHolds φ (C.transition i j hij ∘ v)) :=
  ⟨C.limit_modelsISigma le_rfl hI, C.sigma_succ_iff_exists_stage hI hφ i v⟩

end ArithmeticChain

end Pigeonhole_Principle
