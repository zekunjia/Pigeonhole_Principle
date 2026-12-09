module

public import Pigeonhole_Principle.HomogeneousSequenceRanks
public import Pigeonhole_Principle.PigeonholeCollection

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace PartitionSystem

variable {n : ℕ} {M : Type u} [ExpArith M]
variable (P : PartitionSystem n M)

theorem no_homogeneous_sharp_of_php
    (hI : ModelsFirstOrderISigma n M) (hPHP : ModelsPHP (n + 1) M)
    (hT : P.Total) {b K t i : M} (hwidth : P.WidthAtMost (b + 1)) (hi : i < 2) :
    ¬ P.HomogeneousSequence K t (b + 2) i := by
  intro hhom
  have hhom' : P.HomogeneousSequence K t ((b + 1) + 1) i := by
    simpa only [add_assoc, one_add_one_eq_two] using hhom
  obtain ⟨p, θ, hθ, v, hinj⟩ :=
    P.exists_formulaInjection_of_homogeneous_sequence hI hT hwidth hi hhom'
  exact hPHP θ hθ v b hinj

theorem no_homogeneous_sharp_of_collection
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M)
    (hT : P.Total) {b K t i : M} (hwidth : P.WidthAtMost (b + 1)) (hi : i < 2) :
    ¬ P.HomogeneousSequence K t (b + 2) i :=
  P.no_homogeneous_sharp_of_php hI (modelsPHP_of_collection hI hB) hT hwidth hi

theorem no_formula_homogeneous_sharp_of_collection
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M)
    (hT : P.Total) {b t i : M} (hwidth : P.WidthAtMost (b + 1)) (hi : i < 2) :
    ¬ PairFormulaHomogeneousSequence
      (comparisonFormula.{u} P.system.formula P.system.isPi)
      (Fin.snoc P.system.values P.size) (b + 2) P.size t i := by
  intro hhom
  exact P.no_homogeneous_sharp_of_collection hI hB hT hwidth hi
    ((P.comparisonFormula_homogeneous_iff hI _ _ _).mp hhom)

end PartitionSystem

end Pigeonhole_Principle
