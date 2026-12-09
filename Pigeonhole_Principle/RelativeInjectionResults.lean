module

public import Pigeonhole_Principle.ComparisonBoundsAndPigeonhole

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {n : ℕ}

def ModelsRelativeInjectionExclusion (n c : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (θ : FOFormula (p + 2)), θ.IsSigma (n + 1) →
    ∀ (v : Fin p → M) (b : M), 0 < b →
      ¬ FormulaInjection θ v (b + ceilDivM b (c : M)) b

theorem modelsRelativeInjectionExclusion_of_wphp
    (hI : ModelsFirstOrderISigma n M) (c : ℕ) (hc : 0 < c)
    (hW : ModelsWPHP (n + 1) M) : ModelsRelativeInjectionExclusion n c M := by
  intro p θ hθ v b hb hinj
  let g := b + ceilDivM b (c : M)
  have hg : 0 < g := hb.trans_le le_self_add
  obtain ⟨P, _hsize, hT, hwidth, t, hhom⟩ :=
    exists_partition_of_formulaInjection hI θ hθ v g b hg hinj
  have hb1 : 1 ≤ b := by simpa only [zero_add] using add_one_le_iff.mpr hb
  exact modelsRelativeComparisonBound_of_wphp hI hW c hc P hT b hb1 hwidth
    (g + 1) t 0 zero_lt_two hhom

theorem modelsWPHP_of_relativeInjectionExclusion
    (hI0 : ModelsISigma 0 M ∅) (c : ℕ) (hc : 0 < c)
    (hR : ModelsRelativeInjectionExclusion n c M) : ModelsWPHP (n + 1) M := by
  intro p θ hθ v b hb hinj
  have hcM : (0 : M) < (c : M) := by
    simpa only [Nat.cast_zero] using (natCast_strictMono (M := M)) hc
  have hc1 : (1 : M) ≤ (c : M) := by
    simpa only [zero_add] using add_one_le_iff.mpr hcM
  have hceil : ceilDivM b (c : M) ≤ b := (ceilDivM_le_iff hI0 hcM).mpr (by
    calc b = 1 * b := (one_mul _).symm
         _ ≤ (c : M) * b := mul_le_mul_of_nonneg_right hc1 zero_le)
  have hg : b + ceilDivM b (c : M) ≤ 2 * b := by
    calc
      b + ceilDivM b (c : M) ≤ b + b := add_le_add le_rfl hceil
      _ = 2 * b := (two_mul _).symm
  exact hR θ hθ v b hb (hinj.restrict hg)

/-- For any positive standard c, weak pigeonhole for Σₙ₊₁ formulas is equivalent over IΣₙ to
excluding Σₙ₊₁-definable injections [0, b + ⌈b/c⌉) → [0, b) for all b > 0. -/
theorem weakPigeonhole_iff_relative_injection_exclusion (hI : ModelsFirstOrderISigma n M) (c : ℕ) (hc : 0 < c) :
    ModelsWPHP (n + 1) M ↔ ModelsRelativeInjectionExclusion n c M :=
  ⟨modelsRelativeInjectionExclusion_of_wphp hI c hc,
    modelsWPHP_of_relativeInjectionExclusion
      ((modelsFirstOrderISigma_iff 0 M).mp hI.zero) c hc⟩

end Pigeonhole_Principle
