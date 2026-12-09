module

public import Pigeonhole_Principle.ComparisonColoring
public import Pigeonhole_Principle.CutoffComparisonTables
public import Pigeonhole_Principle.MonotoneClassCrossings

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem BoundedClassOrder.congr_on {s : M} {E Q E' Q' : M → M → Prop}
    (h : BoundedClassOrder s E Q)
    (hE : ∀ x < s, ∀ y < s, E' x y ↔ E x y)
    (hQ : ∀ x < s, ∀ y < s, Q' x y ↔ Q x y) :
    BoundedClassOrder s E' Q' where
  refl := fun x hx ↦ (hE x hx x hx).mpr (h.refl x hx)
  symm := fun x hx y hy hxy ↦
    (hE y hy x hx).mpr (h.symm x hx y hy ((hE x hx y hy).mp hxy))
  trans := fun x hx y hy z hz hxy hyz ↦
    (hE x hx z hz).mpr
      (h.trans x hx y hy z hz ((hE x hx y hy).mp hxy) ((hE y hy z hz).mp hyz))
  irrefl := fun x hx hxx ↦ h.irrefl x hx ((hQ x hx x hx).mp hxx)
  lt_trans := fun x hx y hy z hz hxy hyz ↦
    (hQ x hx z hz).mpr
      (h.lt_trans x hx y hy z hz ((hQ x hx y hy).mp hxy) ((hQ y hy z hz).mp hyz))
  left_congr := fun x hx y hy z hz hxy ↦
    (hQ x hx z hz).trans
      ((h.left_congr x hx y hy z hz ((hE x hx y hy).mp hxy)).trans
        (hQ y hy z hz).symm)
  right_congr := fun x hx y hy z hz hyz ↦
    (hQ x hx y hy).trans
      ((h.right_congr x hx y hy z hz ((hE y hy z hz).mp hyz)).trans
        (hQ x hx z hz).symm)

theorem IsClassRepresentatives.congr_on {s A : M} {E F : M → M → Prop}
    (hA : IsClassRepresentatives s E A)
    (hEF : ∀ x < s, ∀ y < s, E x y ↔ F x y) :
    IsClassRepresentatives s F A := by
  refine ⟨hA.1, fun x hx ↦ (hA.2 x hx).trans ?_⟩
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  exact not_congr (hEF y (lt_trans hy hx) x hx)

namespace ComparisonFormula

def TableComparison (T s B x y : M) : Prop :=
  TableColorBelow T s B x y 0 ∨ TableColorBelow T s B y x 1

theorem delta0_tableComparison (hI0 : ModelsISigma 0 M ∅) (T s B : M) :
    Delta0Definable (fun v : Fin 2 → M ↦ TableComparison T s B (v 0) (v 1)) := by
  have h := delta0_tableColorBelow hI0 T B
  have h0 : Delta0Definable (fun v : Fin 2 → M ↦ TableColorBelow T s B (v 0) (v 1) 0) :=
    h.comp ![(fun _ ↦ s), (fun v ↦ v 0), (fun v ↦ v 1), (fun _ ↦ 0)]
      (by intro i; fin_cases i; exact .const s; exact .var 0; exact .var 1; exact .const 0)
  have h1 : Delta0Definable (fun v : Fin 2 → M ↦ TableColorBelow T s B (v 1) (v 0) 1) :=
    h.comp ![(fun _ ↦ s), (fun v ↦ v 1), (fun v ↦ v 0), (fun _ ↦ 1)]
      (by intro i; fin_cases i; exact .const s; exact .var 1; exact .var 0; exact .const 1)
  exact h0.or h1

theorem delta0_tableCutoff_fixed (hI0 : ModelsISigma 0 M ∅) (T B : M) :
    Delta0Definable (fun v : Fin 2 → M ↦ TableCutoff T B (v 0) (v 1)) :=
  (delta0_tableCutoff hI0 T).comp ![(fun _ ↦ B), (fun v ↦ v 0), (fun v ↦ v 1)]
    (by intro i; fin_cases i; exact .const B; exact .var 0; exact .var 1)

end ComparisonFormula

namespace PartitionSystem

variable {n : ℕ} (P : PartitionSystem n M)

def WidthAtMost (m : M) : Prop :=
  ∀ B : M, ∃ A : M, IsClassRepresentatives P.size (P.Cutoff B) A ∧
    cardMask P.size A ≤ m

def SeparatedCompare (hI : ModelsFirstOrderISigma n M) (B u v : M) : Prop :=
  ¬ P.Cutoff B u v ∧ P.Compare hI u v

theorem separatedCompare_of_cutoff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) {u v u' v' : M}
    (hu : u < P.size) (hv : v < P.size) (hu' : u' < P.size) (hv' : v' < P.size)
    (h : P.SeparatedCompare hI B u v)
    (huu' : P.Cutoff B u' u) (hvv' : P.Cutoff B v' v) :
    P.SeparatedCompare hI B u' v' := by
  refine ⟨?_, P.compare_of_cutoff hI hT B hu hv hu' hv' h.2 h.1 huu' hvv'⟩
  intro he
  exact h.1 (P.cutoff_trans B hu hu' hv (P.cutoff_symm B huu')
    (P.cutoff_trans B hu' hv' hv he hvv'))

theorem separatedCompare_classOrder (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) :
    BoundedClassOrder P.size (P.Cutoff B) (P.SeparatedCompare hI B) where
  refl := fun x _ ↦ P.cutoff_refl B x
  symm := fun _ _ _ _ h ↦ P.cutoff_symm B h
  trans := fun _ hx _ hy _ hz hxy hyz ↦ P.cutoff_trans B hx hy hz hxy hyz
  irrefl := fun x _ h ↦ h.1 (P.cutoff_refl B x)
  lt_trans := by
    intro x hx y hy z hz hxy hyz
    refine ⟨fun hxz ↦ ?_, P.compare_trans hI hT hx hy hz hxy.2 hyz.2⟩
    exact hxy.1 (P.cutoff_convex hI hT B hx hy hz hxy.2 hyz.2 hxz).1
  left_congr := by
    intro x hx y hy z hz hxy
    exact ⟨fun h ↦ P.separatedCompare_of_cutoff hI hT B hx hz hy hz h
        (P.cutoff_symm B hxy) (P.cutoff_refl B z),
      fun h ↦ P.separatedCompare_of_cutoff hI hT B hy hz hx hz h
        hxy (P.cutoff_refl B z)⟩
  right_congr := by
    intro x hx y hy z hz hyz
    exact ⟨fun h ↦ P.separatedCompare_of_cutoff hI hT B hx hy hx hz h
        (P.cutoff_refl B x) (P.cutoff_symm B hyz),
      fun h ↦ P.separatedCompare_of_cutoff hI hT B hx hz hx hy h
        (P.cutoff_refl B x) hyz⟩

theorem tableComparison_iff (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    {B T : M}
    (hTable : ComparisonFormula.IsPairWitnessTable P.system.formula P.system.values P.size B T)
    {u v : M} (hu : u < P.size) (hv : v < P.size) :
    ComparisonFormula.TableComparison T P.size B u v ↔
      P.SeparatedCompare hI B u v := by
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨hraw, hsep⟩ := (hTable.color_iff u v 0).mp h
      exact ⟨hsep, (P.rawColor_zero_iff hI hT hraw.1 hv).mp hraw⟩
    · obtain ⟨hraw, hsep⟩ := (hTable.color_iff v u 1).mp h
      exact ⟨fun he ↦ hsep (P.cutoff_symm B he),
        (P.rawColor_one_iff hI hT hraw.1 hu).mp hraw⟩
  · intro h
    rcases lt_or_gt_of_ne h.2.1 with huv | hvu
    · exact Or.inl ((hTable.color_iff u v 0).mpr
        ⟨(P.rawColor_zero_iff hI hT huv hv).mpr h.2, h.1⟩)
    · exact Or.inr ((hTable.color_iff v u 1).mpr
        ⟨(P.rawColor_one_iff hI hT hvu hu).mpr h.2,
          fun he ↦ h.1 (P.cutoff_symm B he)⟩)

theorem exists_cutoff_class_representatives (hI : ModelsFirstOrderISigma n M) (B : M) :
    ∃ A : M, IsClassRepresentatives P.size (P.Cutoff B) A := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨T, hT⟩ := ComparisonFormula.exists_pairWitnessTable hI
    P.system.formula P.system.isPi P.system.values P.size B
  obtain ⟨A, hA⟩ := exists_class_representatives hI0 P.size
    (ComparisonFormula.delta0_tableCutoff_fixed hI0 T B)
  exact ⟨A, hA.congr_on (fun x hx y hy ↦ hT.cutoff_iff le_rfl hx hy)⟩

theorem monotone_class_crossings_of_representatives
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) {m A : M} (hA : IsClassRepresentatives P.size (P.Cutoff B) A)
    (hwidth : cardMask P.size A ≤ m) (K t g : M)
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hstep : ∀ j < g, P.Cutoff B (seqAt K t j) (seqAt K t (j + 1)) ∨
      P.Compare hI (seqAt K t j) (seqAt K t (j + 1))) :
    ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔
        ¬ P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))) ∧
      cardMask g D + 1 ≤ m := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨T, hTable⟩ := ComparisonFormula.exists_pairWitnessTable hI
    P.system.formula P.system.isPi P.system.values P.size B
  let E := ComparisonFormula.TableCutoff T B
  let Q := ComparisonFormula.TableComparison T P.size B
  have hEq (u : M) (hu : u < P.size) (v : M) (hv : v < P.size) :
      E u v ↔ P.Cutoff B u v := hTable.cutoff_iff le_rfl hu hv
  have hQq (u : M) (hu : u < P.size) (v : M) (hv : v < P.size) :
      Q u v ↔ P.SeparatedCompare hI B u v := P.tableComparison_iff hI hT hTable hu hv
  have hO : BoundedClassOrder P.size E Q :=
    (P.separatedCompare_classOrder hI hT B).congr_on hEq hQq
  have hA' : IsClassRepresentatives P.size E A :=
    hA.congr_on (fun u hu v hv ↦ (hEq u hu v hv).symm)
  obtain ⟨D, hD, hDs, hcard⟩ := coded_class_crossings_le_pred hI0 hO
    (ComparisonFormula.delta0_tableCutoff_fixed hI0 T B)
    (ComparisonFormula.delta0_tableComparison hI0 T P.size B)
    hA' hwidth K t g hbound (fun j hj ↦ by
      have hj0 := hbound j hj.le
      have hj1 := hbound (j + 1) (add_one_le_iff.mpr hj)
      by_cases he : P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))
      · exact Or.inl ((hEq _ hj0 _ hj1).mpr he)
      · exact Or.inr ((hQq _ hj0 _ hj1).mpr ⟨he, (hstep j hj).resolve_left he⟩))
  refine ⟨D, hD, fun j hj ↦ ?_, hcard⟩
  exact (hDs j hj).trans (not_congr (hEq _ (hbound j hj.le) _
    (hbound (j + 1) (add_one_le_iff.mpr hj))))

theorem monotone_class_crossings
    (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) {m : M} (hwidth : P.WidthAtMost m) (K t g : M)
    (hbound : ∀ j ≤ g, seqAt K t j < P.size)
    (hstep : ∀ j < g, P.Cutoff B (seqAt K t j) (seqAt K t (j + 1)) ∨
      P.Compare hI (seqAt K t j) (seqAt K t (j + 1))) :
    ∃ D < exp2 g,
      (∀ j < g, bitM D j = 1 ↔
        ¬ P.Cutoff B (seqAt K t j) (seqAt K t (j + 1))) ∧
      cardMask g D + 1 ≤ m := by
  obtain ⟨A, hA, hcard⟩ := hwidth B
  exact P.monotone_class_crossings_of_representatives hI hT B hA hcard K t g hbound hstep

end PartitionSystem

end Pigeonhole_Principle
