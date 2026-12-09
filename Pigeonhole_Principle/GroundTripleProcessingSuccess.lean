module

public import Pigeonhole_Principle.GroundTripleThinning
public import Pigeonhole_Principle.GroundTripleProcessing
public import Pigeonhole_Principle.RobustArrays

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem processRequest_thin_success (hI1 : ModelsFirstOrderISigma 1 M)
    (h : ℕ) (p L l A d₁ d₂ d₃ χ : M)
    (he : ∀ m : ℕ, (m : M) < parameterE0 p)
    (hloss : ((12 * h : ℕ) : M) ≤ parameterE0 p)
    (hclique : ((3 * 6 ^ h : ℕ) : M) ≤ parameterE0 p)
    (hwidth : RobustWidths hI1 (4 * parameterE0 p) (h : M) L l)
    (hd₁ : ∀ j < (h : M), rowAt d₁ j = towerM hI1 (3 * parameterE0 p) (rowAt l j))
    (hd₂ : ∀ j < (h : M), rowAt d₂ j = towerM hI1 (2 * parameterE0 p) (rowAt l j))
    (hd₃ : ∀ j < (h : M), rowAt d₃ j = towerM hI1 (parameterE0 p) (rowAt l j)) :
    let R := processRequest p (h : M) L A d₁ d₂ d₃ χ
    ThinSuccess (h : M) L d₁ (fullSelection (h : M) L) R.array1 (parameterE p) (parameterE0 p) ∧
    ThinSuccess (h : M) L d₂ R.selection1 R.array2 (parameterE p) (parameterE0 p) ∧
    ThinSuccess (h : M) L d₃ R.selection2 R.array3 (parameterE p) (parameterE0 p) ∧
    Selection (h : M) L R.selection1 d₁ ∧
    Selection (h : M) L R.selection2 d₂ ∧
    Selection (h : M) L R.selection3 d₃ ∧
    SelectionRefines (h : M) L R.selection3 R.selection2 ∧
    SelectionRefines (h : M) L R.selection2 R.selection1 ∧
    SelectionRefines (h : M) L R.selection1 (fullSelection (h : M) L) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  let R := processRequest p (h : M) L A d₁ d₂ d₃ χ
  have hF₁ : ∀ π : M, SelectedPairProduct (h : M) L (fullSelection (h : M) L) π →
      TripleBelow (parameterE p + 3) (rowAt R.array1 π) := by
    intro π hπ
    change TripleBelow _ (rowAt (tripleTargetArray p (h : M) L A) π)
    rw [tripleTargetArray_value hI0 _ _ _ _ _ hπ.1.1]
    exact tripleTarget_below hI0 _ _
  have h₁ : ThinSuccess (h : M) L d₁ (fullSelection (h : M) L) R.array1
      (parameterE p) (parameterE0 p) :=
    thin_success_of_tower_phase hI1 h 3 (parameterE0 p) he hloss
      L (fullSelection (h : M) L) l L d₁ R.array1 (parameterE p)
      (fullSelection_selection hI0 _ _)
      (fun j hj ↦ by simpa only [Nat.reduceAdd, Nat.cast_ofNat] using (hwidth j hj).2)
      (fun j hj ↦ by simpa only [Nat.cast_ofNat] using hd₁ j hj) hF₁ hclique
  have hW₁ : Selection (h : M) L R.selection1 d₁ ∧
      SelectionRefines (h : M) L R.selection1 (fullSelection (h : M) L) :=
    (thinChoice_good hI0 _ _ _ _ _ _ _ h₁).1
  have hF₂ : ∀ π : M, SelectedPairProduct (h : M) L R.selection1 π →
      TripleBelow (parameterE p + 3) (rowAt R.array2 π) := by
    intro π hπ
    change TripleBelow _ (rowAt (sequenceTargetArray p (h : M) L A R.color1 0) π)
    rw [sequenceTargetArray_value hI0 _ _ _ _ _ _ _ hπ.1.1]
    exact sequenceTarget_below hI0 _ _ _ _
  have h₂ : ThinSuccess (h : M) L d₂ R.selection1 R.array2
      (parameterE p) (parameterE0 p) :=
    thin_success_of_tower_phase hI1 h 2 (parameterE0 p) he hloss
      L R.selection1 l d₁ d₂ R.array2 (parameterE p) hW₁.1
      (fun j hj ↦ by simpa only [Nat.reduceAdd, Nat.cast_ofNat] using (hd₁ j hj).ge)
      (fun j hj ↦ by simpa only [Nat.cast_ofNat] using hd₂ j hj) hF₂ hclique
  have hW₂ : Selection (h : M) L R.selection2 d₂ ∧
      SelectionRefines (h : M) L R.selection2 R.selection1 :=
    (thinChoice_good hI0 _ _ _ _ _ _ _ h₂).1
  have hF₃ : ∀ π : M, SelectedPairProduct (h : M) L R.selection2 π →
      TripleBelow (parameterE p + 3) (rowAt R.array3 π) := by
    intro π hπ
    change TripleBelow _ (rowAt (sequenceTargetArray p (h : M) L A R.color2 1) π)
    rw [sequenceTargetArray_value hI0 _ _ _ _ _ _ _ hπ.1.1]
    exact sequenceTarget_below hI0 _ _ _ _
  have h₃ : ThinSuccess (h : M) L d₃ R.selection2 R.array3
      (parameterE p) (parameterE0 p) :=
    thin_success_of_tower_phase hI1 h 1 (parameterE0 p) he hloss
      L R.selection2 l d₂ d₃ R.array3 (parameterE p) hW₂.1
      (fun j hj ↦ by simpa only [Nat.reduceAdd, Nat.cast_ofNat] using (hd₂ j hj).ge)
      (fun j hj ↦ by simpa only [Nat.cast_one, one_mul] using hd₃ j hj) hF₃ hclique
  have hW₃ : Selection (h : M) L R.selection3 d₃ ∧
      SelectionRefines (h : M) L R.selection3 R.selection2 :=
    (thinChoice_good hI0 _ _ _ _ _ _ _ h₃).1
  exact ⟨h₁, h₂, h₃, hW₁.1, hW₂.1, hW₃.1, hW₃.2, hW₂.2, hW₁.2⟩

end Pigeonhole_Principle.GroundTriples
