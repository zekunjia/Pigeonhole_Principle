module

public import Pigeonhole_Principle.PartitionCutoffCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem BoundedClassOrder.reverse {s : M} {E Q : M → M → Prop}
    (h : BoundedClassOrder s E Q) : BoundedClassOrder s E (fun x y ↦ Q y x) where
  refl := h.refl
  symm := h.symm
  trans := h.trans
  irrefl := h.irrefl
  lt_trans := fun x hx y hy z hz hxy hyz ↦ h.lt_trans z hz y hy x hx hyz hxy
  left_congr := fun x hx y hy z hz hxy ↦ h.right_congr z hz x hx y hy hxy
  right_congr := fun x hx y hy z hz hyz ↦ h.left_congr y hy z hz x hx hyz

namespace PartitionSystem

variable {n : ℕ} (P : PartitionSystem n M)

theorem antitone_class_crossings (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) {m : M} (hwidth : P.WidthAtMost m) (K t g : M)
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hstep : ∀ j < g, P.Cutoff B (seqAt K t j) (seqAt K t (j + 1)) ∨
      P.Compare hI (seqAt K t (j + 1)) (seqAt K t j)) :
    ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔
        ¬ P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))) ∧
      cardMask g D + 1 ≤ m := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨A, hA, hcard⟩ := hwidth B
  obtain ⟨T, hTable⟩ := ComparisonFormula.exists_pairWitnessTable hI
    P.system.formula P.system.isPi P.system.values P.size B
  let E := ComparisonFormula.TableCutoff T B
  let Q := ComparisonFormula.TableComparison T P.size B
  have hEq (u : M) (hu : u < P.size) (v : M) (hv : v < P.size) :
      E u v ↔ P.Cutoff B u v := hTable.cutoff_iff le_rfl hu hv
  have hQq (u : M) (hu : u < P.size) (v : M) (hv : v < P.size) :
      Q u v ↔ P.SeparatedCompare hI B u v := P.tableComparison_iff hI hT hTable hu hv
  have hO : BoundedClassOrder P.size E (fun x y ↦ Q y x) :=
    ((P.separatedCompare_classOrder hI hT B).congr_on hEq hQq).reverse
  have hA' : IsClassRepresentatives P.size E A :=
    hA.congr_on (fun u hu v hv ↦ (hEq u hu v hv).symm)
  have hQ : Delta0Definable (fun v : Fin 2 → M ↦ Q (v 1) (v 0)) :=
    (ComparisonFormula.delta0_tableComparison hI0 T P.size B).reindex ![1, 0]
  obtain ⟨D, hD, hDs, hcardD⟩ := coded_class_crossings_le_pred hI0 hO
    (ComparisonFormula.delta0_tableCutoff_fixed hI0 T B) hQ hA' hcard K t g hbound (by
      intro j hj
      have hj0 := hbound j hj.le
      have hj1 := hbound (j + 1) (add_one_le_iff.mpr hj)
      by_cases he : P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))
      · exact Or.inl ((hEq _ hj0 _ hj1).mpr he)
      · exact Or.inr ((hQq _ hj1 _ hj0).mpr
          ⟨fun hrev ↦ he (P.cutoff_symm B hrev), (hstep j hj).resolve_left he⟩))
  exact ⟨D, hD, fun j hj ↦ (hDs j hj).trans
    (not_congr (hEq _ (hbound j hj.le) _ (hbound (j + 1) (add_one_le_iff.mpr hj)))), hcardD⟩

theorem resolved_crossings_of_one_color
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total) (B b K t g i : M)
    (hwidth : P.WidthAtMost (b + 1)) (hi : i < 2)
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hinc : ∀ j < g, seqAt K t j < seqAt K t (j + 1))
    (hcolor : ∀ j < g, ¬ P.Cutoff B (seqAt K t j) (seqAt K t (j + 1)) →
      ComparisonFormula.RawColor P.system.formula P.system.values P.size
        (seqAt K t j) (seqAt K t (j + 1)) i) :
    ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔
        ¬ P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))) ∧ cardMask g D ≤ b := by
  have hresult : ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔
        ¬ P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))) ∧ cardMask g D + 1 ≤ b + 1 := by
    rcases eq_zero_or_one_of_lt_two hi with rfl | rfl
    · apply P.monotone_class_crossings hI hT B hwidth K t g hbound
      intro j hj
      by_cases he : P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))
      · exact Or.inl he
      · exact Or.inr ((P.rawColor_zero_iff hI hT (hinc j hj)
          (hbound (j + 1) (add_one_le_iff.mpr hj))).mp (hcolor j hj he))
    · apply P.antitone_class_crossings hI hT B hwidth K t g hbound
      intro j hj
      by_cases he : P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))
      · exact Or.inl he
      · exact Or.inr ((P.rawColor_one_iff hI hT (hinc j hj)
          (hbound (j + 1) (add_one_le_iff.mpr hj))).mp (hcolor j hj he))
  obtain ⟨D, hD, hDs, hcard⟩ := hresult
  exact ⟨D, hD, hDs, (add_le_add_iff_right 1).mp hcard⟩

end PartitionSystem

end Pigeonhole_Principle
