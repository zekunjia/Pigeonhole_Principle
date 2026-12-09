module

public import Pigeonhole_Principle.CodedPairProductDefinability
public import Pigeonhole_Principle.InternalTowers

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u v

variable {M : Type u} [ExpArith M]

def RobustWidths (hI1 : ModelsFirstOrderISigma 1 M) (δ h L l : M) : Prop :=
  ∀ j < h, 2 ≤ rowAt l j ∧ towerM hI1 δ (rowAt l j) ≤ rowAt L j

def ArrayWitnessList (Φ : FOFormula 3) (p h L W A Z : M) : Prop :=
  ∀ π : M, SelectedPairProduct h L W π →
    FOHolds Φ ![rowAt Z π, rowAt A π, p]

def RobustIn {A : Type v} (hI1 : ModelsFirstOrderISigma 1 M)
    (e : A → M) (δ : M) (Φ : FOFormula 3) (p : M) : Prop :=
  ∀ (h : ℕ) (L l : A), RobustWidths hI1 δ (h : M) (e L) (e l) →
    ∀ a : M, ∃ W Z : M,
      Selection (h : M) (e L) W (e l) ∧
      ArrayWitnessList Φ p (h : M) (e L) W a Z

theorem robustWidths_zero (hI1 : ModelsFirstOrderISigma 1 M) (δ L l : M) :
    RobustWidths hI1 δ 0 L l := by
  exact fun j hj ↦ (not_lt_of_ge zero_le hj).elim

theorem ArrayWitnessList.mono {Φ : FOFormula 3} {p h L U V a Z : M}
    (hUV : SelectionRefines h L U V) (hZ : ArrayWitnessList Φ p h L V a Z) :
    ArrayWitnessList Φ p h L U a Z := by
  intro π hπ
  exact hZ π (hπ.mono hUV)

theorem arrayWitnessList_zero_iff (Φ : FOFormula 3) (p L W a Z : M) :
    ArrayWitnessList Φ p 0 L W a Z ↔ FOHolds Φ ![rowAt Z 0, rowAt a 0, p] := by
  constructor
  · intro h
    exact h 0 ((selectedPairProduct_zero_height L W 0).mpr rfl)
  · intro h π hπ
    have hπ0 := (selectedPairProduct_zero_height L W π).mp hπ
    simpa only [hπ0] using h

theorem RobustIn.total {A : Type v} [Nonempty A]
    {hI1 : ModelsFirstOrderISigma 1 M} {e : A → M} {δ p : M} {Φ : FOFormula 3}
    (hrob : RobustIn hI1 e δ Φ p) (s : M) :
    ∃ w : M, FOHolds Φ ![w, s, p] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨a, ha⟩ := exists_row_zero hI0 s
  let L : A := Classical.choice inferInstance
  obtain ⟨W, Z, _hW, hZ⟩ := hrob 0 L L
    (by simpa only [Nat.cast_zero] using robustWidths_zero hI1 δ (e L) (e L)) a
  have h := (arrayWitnessList_zero_iff Φ p (e L) W a Z).mp (by
    simpa only [Nat.cast_zero] using hZ)
  rw [ha] at h
  exact ⟨rowAt Z 0, h⟩

end Pigeonhole_Principle
