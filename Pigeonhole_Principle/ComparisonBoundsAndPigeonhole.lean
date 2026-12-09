module

public import Pigeonhole_Principle.ComparisonBoundSchemes
public import Pigeonhole_Principle.FullDomainGraphSystems
public import Pigeonhole_Principle.HomogeneousSequenceRanksConsequences
public import Pigeonhole_Principle.PartitionConcentrationBound
public import Pigeonhole_Principle.IndividualConcentrationResults
public import Pigeonhole_Principle.PathSystemConcentration
public import Pigeonhole_Principle.BalancedSubsetSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem modelsRelativeComparisonBound_of_wphp
    (hI : ModelsFirstOrderISigma n M) (hW : ModelsWPHP (n + 1) M)
    (c : ℕ) (hc : 0 < c) : ModelsRelativeComparisonBound n c M := by
  intro P hT b hb hwidth K t i hi
  exact P.no_homogeneous_of_wphp hI hW hT hb hwidth c hc K t i hi

theorem modelsWPHP_of_relativeComparisonBound
    (hI : ModelsFirstOrderISigma n M) (c : ℕ) (hc : 0 < c)
    (hR : ModelsRelativeComparisonBound n c M) : ModelsWPHP (n + 1) M := by
  intro p θ hθ v h hh hinj
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hcm : (0 : M) < (c : M) := by
    simpa only [Nat.cast_zero] using ExpArith.natCast_strictMono hc
  have hcone : (1 : M) ≤ (c : M) := by
    simpa only [zero_add] using add_one_le_iff.mpr hcm
  have hone : (1 : M) ≤ h := by simpa only [zero_add] using add_one_le_iff.mpr hh
  have hceil : ceilDivM h (c : M) ≤ h := (ceilDivM_le_iff hI0 hcm).mpr (by
    calc
      h = 1 * h := (one_mul h).symm
      _ ≤ (c : M) * h := mul_le_mul_of_nonneg_right hcone zero_le)
  let g : M := h + ceilDivM h (c : M)
  have hg : 0 < g := lt_of_lt_of_le hh le_self_add
  have hgle : g ≤ 2 * h := by
    calc
      g ≤ h + h := add_le_add_right hceil h
      _ = 2 * h := (two_mul h).symm
  obtain ⟨P, _hsize, hT, hwidth, t, hhom⟩ :=
    exists_partition_of_formulaInjection hI θ hθ v g h hg (hinj.restrict hgle)
  exact hR P hT h hone hwidth (g + 1) t 0 zero_lt_two hhom

theorem modelsRelativeComparisonBound_iff_wphp
    (hI : ModelsFirstOrderISigma n M) (c : ℕ) (hc : 0 < c) :
    ModelsRelativeComparisonBound n c M ↔ ModelsWPHP (n + 1) M :=
  ⟨modelsWPHP_of_relativeComparisonBound hI c hc,
    fun hW ↦ modelsRelativeComparisonBound_of_wphp hI hW c hc⟩

theorem modelsHalfRelativeComparisonBound
    (hI : ModelsFirstOrderISigma n M) (c : ℕ) (hc : 0 < c) :
    ModelsHalfRelativeComparisonBound n c M := by
  intro P hhalf b hb hwidth K t i hi
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact P.no_homogeneous_of_concentrated hI (hhalf.concentrated hI0)
    hb hwidth c hc K t i hi

theorem modelsSharpComparisonBound_of_collection
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M) :
    ModelsSharpComparisonBound n M := by
  intro P hT b _hb hwidth K t i hi
  exact P.no_homogeneous_sharp_of_collection hI hB hT hwidth hi

theorem ModelsSharpComparisonBound.half
    (hS : ModelsSharpComparisonBound n M) (hI0 : ModelsISigma 0 M ∅) :
    ModelsHalfSharpComparisonBound n M :=
  fun P hhalf ↦ hS P (hhalf.total hI0)

theorem ModelsHalfSharpComparisonBound.excludes_intervalSystem
    (hS : ModelsHalfSharpComparisonBound n M) (hI : ModelsFirstOrderISigma n M)
    (b : M) (hb : 0 < b) (S : WitnessSystem n M)
    (hdom : ∀ x : M, S.Mem x ↔ x < b + 1) (hhalf : S.HalfConcentrated)
    (hstage : ∀ W D : M, S.IsStage W D → cardMask S.bound D ≤ b) : False := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hg : 0 < b + 1 := lt_trans hb (ExpArith.lt_add_one b)
  have hb1 : (1 : M) ≤ b := by simpa only [zero_add] using add_one_le_iff.mpr hb
  let P := PathSystem.partition S hI0 (b + 1) hg
  have hT : S.Total := hhalf.total hI0
  have hP : P.system.HalfConcentrated :=
    PathSystem.halfConcentrated S hI hI0 (b + 1) hdom hhalf
  have hwidth : P.WidthAtMost (b + 1) :=
    PathSystem.width_atMost S hI hI0 (b + 1) b hg hdom hstage
  obtain ⟨t, hhom, _ht⟩ :=
    PathSystem.exists_identity_homogeneous S hI hI0 (b + 1) hg hdom hT
  have hhom' : P.HomogeneousSequence ((b + 1) + 1) t (b + 2) 0 := by
    simpa only [add_assoc, one_add_one_eq_two] using hhom
  exact hS P hP b hb1 hwidth ((b + 1) + 1) t 0 zero_lt_two hhom'

theorem modelsCollection_of_halfSharpComparisonBound
    (hI : ModelsFirstOrderISigma n M) (hS : ModelsHalfSharpComparisonBound n M) :
    ModelsFirstOrderBSigma (n + 1) M := by
  classical
  apply modelsCollection_of_php hI
  by_contra hnot
  obtain ⟨p, θ, hθ, v, b, hb, hinj⟩ := exists_formulaInjection_of_not_modelsPHP hnot
  obtain ⟨S, _hB, hdom, hT, hstage⟩ :=
    exists_full_graphSystem_of_formulaInjection hI θ hθ v (b + 1) b hinj
  by_cases hhalf : S.HalfConcentrated
  · exact hS.excludes_intervalSystem hI b hb S hdom hhalf hstage
  · have hnW : ¬ ModelsWPHP (n + 1) M := by
      intro hW
      exact hhalf (((wphp_iff_allTotalConcentrated hI).mp hW S hT).halfConcentrated)
    unfold ModelsWPHP at hnW
    push Not at hnW
    obtain ⟨q, φ, hφ, w, h, hh, hinj'⟩ := hnW
    obtain ⟨b', hb', T, _hTb, hTdom, _hTtotal, hThalf, hTstage⟩ :=
      exists_balancedSubsetSystem_of_formulaInjection hI φ hφ w h hh hinj'
    exact hS.excludes_intervalSystem hI b' hb' T hTdom hThalf hTstage

theorem modelsHalfSharpComparisonBound_iff_collection
    (hI : ModelsFirstOrderISigma n M) :
    ModelsHalfSharpComparisonBound n M ↔ ModelsFirstOrderBSigma (n + 1) M := by
  constructor
  · exact modelsCollection_of_halfSharpComparisonBound hI
  · intro hB
    exact (modelsSharpComparisonBound_of_collection hI hB).half
      ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)

theorem modelsSharpComparisonBound_iff_collection
    (hI : ModelsFirstOrderISigma n M) :
    ModelsSharpComparisonBound n M ↔ ModelsFirstOrderBSigma (n + 1) M := by
  constructor
  · intro hS
    exact modelsCollection_of_halfSharpComparisonBound hI
      (hS.half ((modelsFirstOrderISigma_iff 0 M).mp hI.zero))
  · exact modelsSharpComparisonBound_of_collection hI

/-- For total partition systems of width at most b + 1, excluding homogeneous comparison
sequences of length b + ⌈b/c⌉ + 1 characterizes weak pigeonhole. Excluding length b + 2
characterizes collection, even for half-concentrated systems. -/
theorem comparison_bounds_characterize_weakPigeonhole_and_collection (hI : ModelsFirstOrderISigma n M) (c : ℕ) (hc : 0 < c) :
    (ModelsRelativeComparisonBound n c M ↔ ModelsWPHP (n + 1) M) ∧
    ModelsHalfRelativeComparisonBound n c M ∧
    (ModelsSharpComparisonBound n M ↔ ModelsFirstOrderBSigma (n + 1) M) ∧
    (ModelsHalfSharpComparisonBound n M ↔ ModelsFirstOrderBSigma (n + 1) M) :=
  ⟨modelsRelativeComparisonBound_iff_wphp hI c hc,
    modelsHalfRelativeComparisonBound hI c hc,
    modelsSharpComparisonBound_iff_collection hI,
    modelsHalfSharpComparisonBound_iff_collection hI⟩

end Pigeonhole_Principle
