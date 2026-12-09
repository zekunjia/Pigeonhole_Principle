module

public import Pigeonhole_Principle.IndividualConcentration
public import Pigeonhole_Principle.HalfConcentrationRows
public import Pigeonhole_Principle.HalfConcentrationTotal
public import Pigeonhole_Principle.EmptyConcentration

@[expose] public section

namespace Pigeonhole_Principle

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem concentrated_of_halfConcentrated (hI0 : ModelsISigma 0 M ∅)
    (S : WitnessSystem n M) : S.HalfConcentrated → S.Concentrated :=
  fun h ↦ h.concentrated hI0

theorem rowConcentrated_of_rowHalfConcentrated (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) : S.RowHalfConcentrated → S.RowConcentrated := by
  intro h
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact ((h.halfConcentrated hI0).concentrated hI0).rowConcentrated hI

namespace WitnessSystem

theorem rowHalfConcentrated_iff_rowConcentrated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) :
    S.RowHalfConcentrated ↔ S.RowConcentrated :=
  ⟨rowConcentrated_of_rowHalfConcentrated hI S, fun h ↦ h.rowHalfConcentrated⟩

theorem RowHalfConcentrated.total {S : WitnessSystem n M}
    (h : S.RowHalfConcentrated) (hI0 : ModelsISigma 0 M ∅) : S.Total :=
  (h.halfConcentrated hI0).total hI0

end WitnessSystem

end Pigeonhole_Principle
