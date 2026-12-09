module

public import Pigeonhole_Principle.WPHPFromRanks
public import Pigeonhole_Principle.WPHPFromConcentration
public import Pigeonhole_Principle.WeightedUnitEquivalence
public import Pigeonhole_Principle.RankCounterexamples
public import Pigeonhole_Principle.CodedWeightSums
public import Pigeonhole_Principle.CodedWeightRepresentations
public import Pigeonhole_Principle.WitnessWeightSums

@[expose] public section

namespace Pigeonhole_Principle

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem wphp_iff_allTotalUnitHalf (hI : ModelsFirstOrderISigma n M) :
    ModelsWPHP (n + 1) M ↔ AllTotalUnitHalf n M :=
  ⟨modelsWPHP_implies_allTotalUnitHalf hI,
    allTotalUnitHalf_implies_modelsWPHP hI⟩

theorem wphp_iff_allTotalConcentrated (hI : ModelsFirstOrderISigma n M) :
    ModelsWPHP (n + 1) M ↔ AllTotalConcentrated n M :=
  (wphp_iff_allTotalUnitHalf hI).trans
    (allTotalConcentrated_iff_allTotalUnitHalf
      ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)).symm

theorem wphp_iff_allTotalRowConcentrated (hI : ModelsFirstOrderISigma n M) :
    ModelsWPHP (n + 1) M ↔ AllTotalRowConcentrated n M :=
  (wphp_iff_allTotalConcentrated hI).trans
    (allTotalConcentrated_iff_allTotalRowConcentrated hI)

/-- Weak pigeonhole for Σₙ₊₁ formulas is equivalent to concentration for every total Πₙ
witness relation on a coded domain. Equivalently, in each nonempty total system some
witness bound covers more than half the domain. -/
theorem weakPigeonhole_iff_weighted_and_unit_concentration (hI : ModelsFirstOrderISigma n M) :
    (ModelsWPHP (n + 1) M ↔ AllTotalRowConcentrated n M) ∧
    (AllTotalRowConcentrated n M ↔ AllTotalUnitHalf n M) :=
  ⟨wphp_iff_allTotalRowConcentrated hI,
    (allTotalConcentrated_iff_allTotalRowConcentrated hI).symm.trans
      (allTotalConcentrated_iff_allTotalUnitHalf
        ((modelsFirstOrderISigma_iff 0 M).mp hI.zero))⟩

theorem modelsWPHP_nat (n : ℕ) : ModelsWPHP n ℕ := by
  classical
  intro p θ _hθ v h hh hinj
  let f : Fin (2 * h) → Fin h := fun x ↦
    ⟨Classical.choose (hinj.1 x.val x.isLt), (Classical.choose_spec (hinj.1 x.val x.isLt)).1⟩
  have hgraph (x : Fin (2 * h)) : FOHolds θ (Fin.snoc (Fin.snoc v x.val) (f x).val) :=
    (Classical.choose_spec (hinj.1 x.val x.isLt)).2
  have hf : Function.Injective f := by
    intro x x' heq
    apply Fin.ext
    exact (hinj.2 x.val x.isLt x'.val x'.isLt (f x).val (f x).isLt
      (f x').val (f x').isLt (hgraph x) (hgraph x')).mpr (congrArg Fin.val heq)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

theorem allTotalConcentrated_nat (n : ℕ) : AllTotalConcentrated n ℕ :=
  (wphp_iff_allTotalConcentrated (modelsFirstOrderISigma_nat n)).mp (modelsWPHP_nat (n + 1))

theorem allTotalRowConcentrated_nat (n : ℕ) : AllTotalRowConcentrated n ℕ :=
  (wphp_iff_allTotalRowConcentrated (modelsFirstOrderISigma_nat n)).mp (modelsWPHP_nat (n + 1))

end Pigeonhole_Principle
