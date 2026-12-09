module

public import Pigeonhole_Principle.PartitionCutoffCoding
public import Pigeonhole_Principle.ComparisonHomogeneousSequences
public import Pigeonhole_Principle.RankedInjection
public import Pigeonhole_Principle.WitnessStages
public import Pigeonhole_Principle.WeightedConcentration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace PartitionSystem

variable {n : ℕ} {M : Type*} [ExpArith M]
variable (P : PartitionSystem n M)

structure IsAdjacentSystem (K t g : M) (S : WitnessSystem n M) : Prop where
  bound_eq : S.bound = g
  mem_iff : ∀ j : M, S.Mem j ↔ j < g
  rel_iff : ∀ j z : M, S.Rel j z ↔
    P.system.Rel (unorderedPair (seqAt K t j) (seqAt K t (j + 1))) z

theorem exists_adjacent_system (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (K t g : M) (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hmono : ∀ j l : M, j < l → l ≤ g →
      P.Compare hI (seqAt K t j) (seqAt K t l)) :
    ∃ S : WitnessSystem n M, P.IsAdjacentSystem K t g S ∧ S.Total := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let edge : M → M := fun j ↦ unorderedPair (seqAt K t j) (seqAt K t (j + 1))
  have hedge : Delta0Function (fun v : Fin 1 → M ↦ edge (v 0)) :=
    Delta0Function.unorderedPair hI0
      (Delta0Function.seq hI0 (.const K) (.const t) (.var 0))
      (Delta0Function.seq hI0 (.const K) (.const t)
        ((Delta0Function.var 0).add (.const 1)))
  have hmem (j : M) (hj : j < g) : P.system.Mem (edge j) :=
    P.unorderedPair_mem (hbound j hj.le)
      (hbound (j + 1) (add_one_le_iff.mpr hj))
      (hmono j (j + 1) (ExpArith.lt_add_one j) (add_one_le_iff.mpr hj)).1
  obtain ⟨A, hA, _hcard, hfull⟩ := exists_full_mask hI0 g
  obtain ⟨S, hB, hcode, hrel, hST⟩ := P.system.exists_pullback hT g A hA
    edge hedge (fun j hj _ ↦ hmem j hj)
  refine ⟨S, ⟨hB, fun j ↦ ?_, hrel⟩, hST⟩
  constructor
  · intro hj
    exact hB ▸ hj.1
  · intro hj
    refine ⟨hB.symm ▸ hj, ?_⟩
    rw [hcode]
    exact hfull j hj

namespace IsAdjacentSystem

variable {P} {K t g : M} {S : WitnessSystem n M}

theorem card_eq (hS : P.IsAdjacentSystem K t g S)
    (hI0 : ModelsISigma 0 M ∅) : cardMask S.bound S.code = g := by
  calc
    cardMask S.bound S.code = S.bound :=
      cardMask_eq_endpoint_of_all_bits hI0 S.bound S.code
        (fun j hj ↦ ((hS.mem_iff j).mpr (hS.bound_eq ▸ hj)).2)
    _ = g := hS.bound_eq

theorem stage_card_le (hS : P.IsAdjacentSystem K t g S)
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {b : M} (hwidth : P.WidthAtMost (b + 1))
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hmono : ∀ j l : M, j < l → l ≤ g →
      P.Compare hI (seqAt K t j) (seqAt K t l))
    {W D : M} (hD : S.IsStage W D) : cardMask S.bound D ≤ b := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨C, _hC, hCs, hcard⟩ := P.monotone_class_crossings hI hT W hwidth K t g
    hbound (fun j hj ↦ Or.inr
      (hmono j (j + 1) (ExpArith.lt_add_one j) (add_one_le_iff.mpr hj)))
  have hDC : cardMask S.bound D = cardMask g C := by
    rw [hS.bound_eq]
    apply cardMask_congr hI0
    intro j hj
    apply bitM_eq_of_one_iff hI0
    have hjS : j < S.bound := hS.bound_eq.symm ▸ hj
    have hfull : bitM S.code j = 1 := ((hS.mem_iff j).mpr hj).2
    have hadj : seqAt K t j ≠ seqAt K t (j + 1) :=
      (hmono j (j + 1) (ExpArith.lt_add_one j) (add_one_le_iff.mpr hj)).1
    rw [hD.2 j hjS, hCs j hj, P.system.not_cutoff_iff]
    simp only [hfull, true_and, hS.rel_iff]
    exact ⟨fun h ↦ ⟨hadj, h⟩, And.right⟩
  rw [hDC]
  exact (add_le_add_iff_right 1).mp hcard

theorem exists_formulaInjection (hS : P.IsAdjacentSystem K t g S)
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total) (hST : S.Total)
    {b : M} (hwidth : P.WidthAtMost (b + 1))
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hmono : ∀ j l : M, j < l → l ≤ g →
      P.Compare hI (seqAt K t j) (seqAt K t l)) :
    ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma (n + 1) ∧
      ∃ v : Fin p → M, FormulaInjection θ v g b := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hTotal : ∀ x < S.bound, bitM S.code x = 1 → ∃ z, S.Rel x z :=
    fun x hx hbit ↦ hST x ⟨hx, hbit⟩
  have hStages : ∀ W : M, ∃ D : M,
      (∀ x < S.bound, bitM D x = 1 ↔ bitM S.code x = 1 ∧ ∃ z < W, S.Rel x z) ∧
        cardMask S.bound D ≤ b := by
    intro W
    obtain ⟨D, hD⟩ := S.stage_exists hI W
    exact ⟨D, hD.2, hS.stage_card_le hI hT hwidth hbound hmono hD⟩
  exact exists_ranked_formulaInjection hI S.pi_relation S.bound S.code g b
    hTotal (hS.card_eq hI0).symm.le hStages

end IsAdjacentSystem

theorem exists_formulaInjection_of_ordered_sequence
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {b K t g : M} (hwidth : P.WidthAtMost (b + 1))
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hmono : ∀ j l : M, j < l → l ≤ g →
      P.Compare hI (seqAt K t j) (seqAt K t l)) :
    ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma (n + 1) ∧
      ∃ v : Fin p → M, FormulaInjection θ v g b := by
  obtain ⟨S, hS, hST⟩ := P.exists_adjacent_system hI hT K t g hbound hmono
  exact hS.exists_formulaInjection hI hT hST hwidth hbound hmono

theorem exists_formulaInjection_of_homogeneous_sequence
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {b K t g i : M} (hwidth : P.WidthAtMost (b + 1)) (hi : i < 2)
    (hhom : P.HomogeneousSequence K t (g + 1) i) :
    ∃ p : ℕ, ∃ θ : FOFormula (p + 2), θ.IsSigma (n + 1) ∧
      ∃ v : Fin p → M, FormulaInjection θ v g b := by
  obtain ⟨d, _hd, hbound, hmono⟩ := P.exists_ordered_sequence hI hT hi hhom
  exact P.exists_formulaInjection_of_ordered_sequence hI hT hwidth hbound hmono

end PartitionSystem

end Pigeonhole_Principle
