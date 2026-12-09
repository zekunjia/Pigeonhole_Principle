module

public import Pigeonhole_Principle.CertifiedTableExistence
public import Pigeonhole_Principle.TableConcentrationDefinitions
public import Pigeonhole_Principle.HalfConcentrationRows

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace WitnessSystem

variable {n : ℕ} (S : WitnessSystem n M)

theorem IsExactTable.tableRemaining_iff {W T H : M} (hT : S.IsExactTable W T) :
    TableRemaining S.bound S.code W T H ↔ S.IsRemaining W H := by
  refine and_congr Iff.rfl (forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_)
  refine iff_congr Iff.rfl (and_congr_right fun hA ↦ not_congr ?_)
  exact exists_congr fun z ↦ and_congr_right fun hz ↦ hT.2 x hx hA z hz

end WitnessSystem

namespace WitnessSystem

variable {n : ℕ} (S : WitnessSystem (n + 1) M)

theorem tableRowConcentration_iff (hI : ModelsFirstOrderISigma (n + 1) M)
    (α : FOFormula (S.parameters + 3)) (hα : α.IsPi n)
    (hneg : ∀ x z : M, (¬ S.Rel x z) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc S.values x) z) t))
    (k : ℕ) (K c L d : M) :
    TableRowConcentration S.formula α k S.values S.bound S.code K c L d ↔
      ∃ W H J e : M, S.IsRemaining W H ∧ CodedRowSum S.bound H K c J e ∧
        (k : M) * seqAt J e S.bound < seqAt L d S.bound := by
  constructor
  · rintro ⟨W, T, C, H, J, e, hT, hH, hsum, hlt⟩
    have hexact : S.IsExactTable W T := hT.exact hneg
    exact ⟨W, H, J, e, (hexact.tableRemaining_iff S).mp hH, hsum, hlt⟩
  · rintro ⟨W, H, J, e, hH, hsum, hlt⟩
    obtain ⟨T, C, hT⟩ := exists_certifiedTable hI S.formula S.isPi α hα S.values
      hneg S.bound S.code W
    have hexact : S.IsExactTable W T := hT.exact hneg
    exact ⟨W, T, C, H, J, e, hT, (hexact.tableRemaining_iff S).mpr hH, hsum, hlt⟩

theorem tableRowHalfConcentrated_iff (hI : ModelsFirstOrderISigma (n + 1) M)
    (α : FOFormula (S.parameters + 3)) (hα : α.IsPi n)
    (hneg : ∀ x z : M, (¬ S.Rel x z) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc S.values x) z) t)) :
    TableRowHalfConcentrated S.formula α S.values S.bound S.code ↔ S.RowHalfConcentrated := by
  constructor
  · intro h K c hc L d hd hpos
    simpa only [Nat.cast_ofNat] using
      (S.tableRowConcentration_iff hI α hα hneg 2 K c L d).mp (h K c hc L d hd hpos)
  · intro h K c hc L d hd hpos
    exact (S.tableRowConcentration_iff hI α hα hneg 2 K c L d).mpr
      (by simpa only [Nat.cast_ofNat] using h K c hc L d hd hpos)

theorem tableRowHalfConcentrated_iff_halfConcentrated
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (α : FOFormula (S.parameters + 3)) (hα : α.IsPi n)
    (hneg : ∀ x z : M, (¬ S.Rel x z) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc S.values x) z) t)) :
    TableRowHalfConcentrated S.formula α S.values S.bound S.code ↔ S.HalfConcentrated := by
  exact (S.tableRowHalfConcentrated_iff hI α hα hneg).trans
    (S.halfConcentrated_iff_rowHalfConcentrated hI).symm

end WitnessSystem

end Pigeonhole_Principle
