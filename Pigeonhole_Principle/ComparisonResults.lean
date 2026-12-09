module

public import Pigeonhole_Principle.PartitionConcentrationBound

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

theorem comparison_order_and_cutoff_convexity (hI : ModelsFirstOrderISigma n M)
    (P : PartitionSystem n M) (hT : P.Total) :
    IsStrictTotalOrder {x : M // x < P.size}
      (fun x y ↦ P.Compare hI x.val y.val) ∧
    (∀ B x y z : M, x < P.size → y < P.size → z < P.size →
      P.Compare hI x y → P.Compare hI y z → P.Cutoff B x z →
        P.Cutoff B x y ∧ P.Cutoff B y z) ∧
    (∀ B x y x' y' : M, x < P.size → y < P.size →
      x' < P.size → y' < P.size →
      P.Compare hI x y → ¬ P.Cutoff B x y →
      P.Cutoff B x' x → P.Cutoff B y' y → P.Compare hI x' y') :=
  ⟨P.compare_strictTotalOrder hI hT,
    fun B _ _ _ hx hy hz ↦ P.cutoff_convex hI hT B hx hy hz,
    fun B _ _ _ _ hx hy hx' hy' ↦ P.compare_of_cutoff hI hT B hx hy hx' hy'⟩

theorem exists_bounded_set_of_class_changes (hI : ModelsFirstOrderISigma n M)
    (P : PartitionSystem n M) (hT : P.Total) (B : M) {A m : M}
    (hA : IsClassRepresentatives P.size (P.Cutoff B) A)
    (hwidth : cardMask P.size A ≤ m) (K t g : M)
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hstep : ∀ j < g, P.Cutoff B (seqAt K t j) (seqAt K t (j + 1)) ∨
      P.Compare hI (seqAt K t j) (seqAt K t (j + 1))) :
    ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔
        ¬ P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))) ∧
      cardMask g D + 1 ≤ m :=
  P.monotone_class_crossings_of_representatives hI hT B hA hwidth K t g hbound hstep

theorem comparison_formula_defines_transitive_coloring (hI : ModelsFirstOrderISigma n M)
    (P : PartitionSystem n M) (hT : P.Total) :
    (comparisonFormula.{u} P.system.formula P.system.isPi).IsSigma (n + 1) ∧
    PairFormulaColoring (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc P.system.values P.size) P.size ∧
    (∀ x y z i : M, x < y → y < z → z < P.size →
      FOHolds (comparisonFormula.{u} P.system.formula P.system.isPi)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.system.values P.size) x) y) i) →
      FOHolds (comparisonFormula.{u} P.system.formula P.system.isPi)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.system.values P.size) y) z) i) →
      FOHolds (comparisonFormula.{u} P.system.formula P.system.isPi)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.system.values P.size) x) z) i)) ∧
    (∀ K t g i : M, i < 2 →
      (P.HomogeneousSequence K t (g + 1) i ↔
        t < exp2 (K * (g + 1)) ∧
        (∀ j ≤ g, seqAt K t j < P.size) ∧
        (∀ j l : M, j < l → l ≤ g → seqAt K t j < seqAt K t l) ∧
        ∀ j l : M, j < l → l ≤ g →
          P.Compare hI (PartitionSystem.comparisonEntry K t g i j)
            (PartitionSystem.comparisonEntry K t g i l))) :=
  ⟨comparisonFormula_isSigma P.system.formula P.system.isPi,
    P.comparisonFormula_coloring hI hT,
    fun _ _ _ _ hxy hyz hz ↦ P.comparisonFormula_trans hI hT hxy hyz hz,
    fun K t g i hi ↦ P.homogeneousSequence_iff_ordered hI hT K t g i hi⟩

theorem homogeneous_sequence_bounds_of_concentrated_partition (hI : ModelsFirstOrderISigma n M)
    (P : PartitionSystem n M) (hconc : P.system.RowConcentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (c : ℕ) (hc : 0 < c) :
    (∀ K t i : M, i < 2 →
      ¬ P.HomogeneousSequence K t (b + ceilDivM b (c : M) + 1) i) ∧
    (∀ K t i : M, i < 2 →
      ¬ P.HomogeneousSequence K t (2 * b + 1) i) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact ⟨fun K t i hi ↦ P.no_homogeneous_of_concentrated hI
      (hconc.concentrated hI0) hb hwidth c hc K t i hi,
    fun K t i hi ↦ P.no_homogeneous_two_mul_add_one hI
      (hconc.concentrated hI0) hb hwidth K t i hi⟩

/-- Under weak pigeonhole, a total partition system of width at most b + 1 has no homogeneous
comparison sequence of length b + ⌈b/c⌉ + 1, for any positive standard c. -/
theorem homogeneous_sequence_bound_of_weakPigeonhole (hI : ModelsFirstOrderISigma n M)
    (hW : ModelsWPHP (n + 1) M) (P : PartitionSystem n M) (hT : P.Total)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (c : ℕ) (hc : 0 < c) :
    ∀ K t i : M, i < 2 →
      ¬ P.HomogeneousSequence K t (b + ceilDivM b (c : M) + 1) i :=
  fun K t i hi ↦ P.no_homogeneous_of_wphp hI hW hT hb hwidth c hc K t i hi

end Pigeonhole_Principle
