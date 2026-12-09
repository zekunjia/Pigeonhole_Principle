module

public import Pigeonhole_Principle.GroundTripleGroundWitnesses
public import Pigeonhole_Principle.DefinableHullLogic
public import Pigeonhole_Principle.SelectedArrayExistenceTransfer

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M]

theorem exists_tower_row (hI1 : ModelsFirstOrderISigma 1 A) (h : ℕ) (g l : A) :
    ∃ R : A, ∀ j < (h : A), rowAt R j = towerM hI1 g (rowAt l j) := by
  have hI0 : ModelsISigma 0 A ∅ := (modelsFirstOrderISigma_iff 0 A).mp hI1.zero
  obtain ⟨R, hR⟩ := Thinning.exists_standard_row hI0
    (fun j : Fin h ↦ towerM hI1 g (rowAt l (j.val : A)))
  refine ⟨R, fun j hj ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
  exact congrFun hR i

theorem tower_row_map {k : ℕ} {e : A → M} (he : IsSigmaElementary k e) (hk : 1 ≤ k)
    (hA1 : ModelsFirstOrderISigma 1 A) (hM1 : ModelsFirstOrderISigma 1 M)
    (h : ℕ) (g l R : A)
    (hR : ∀ j < (h : A), rowAt R j = towerM hA1 g (rowAt l j)) :
    ∀ j < (h : M), rowAt (e R) j = towerM hM1 (e g) (rowAt (e l) j) := by
  have hA0 : ModelsISigma 0 A ∅ := (modelsFirstOrderISigma_iff 0 A).mp hA1.zero
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM1.zero
  intro j hj
  obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
  have ht := congrArg e (hR (i.val : A) (natCast_strictMono i.isLt))
  simpa only [he.map_rowAt hA0 hM0, he.map_natCast,
    IsSigmaElementary.map_towerM (he.mono hk) hA1 hM1] using ht

theorem exists_encodedRequest (hI0 : ModelsISigma 0 A ∅) (h L F d₁ d₂ d₃ : A) :
    ∃ v : A, EncodesRequest v h L F d₁ d₂ d₃ := by
  obtain ⟨v, hv⟩ := Thinning.exists_standard_row hI0 ![h, L, F, d₁, d₂, d₃]
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Thinning.standardRow] using congrFun hv 0
  · simpa [Thinning.standardRow] using congrFun hv 1
  · simpa [Thinning.standardRow] using congrFun hv 2
  · simpa [Thinning.standardRow] using congrFun hv 3
  · simpa [Thinning.standardRow] using congrFun hv 4
  · simpa [Thinning.standardRow] using congrFun hv 5

theorem encodesRequest_map {k : ℕ} {e : A → M} (he : IsSigmaElementary k e)
    (hA0 : ModelsISigma 0 A ∅) (hM0 : ModelsISigma 0 M ∅)
    {v h L F d₁ d₂ d₃ : A} (hv : EncodesRequest v h L F d₁ d₂ d₃) :
    EncodesRequest (e v) (e h) (e L) (e F) (e d₁) (e d₂) (e d₃) := by
  have ht (i : ℕ) (x : A) (hx : rowAt v (i : A) = x) : rowAt (e v) (i : M) = e x := by
    have hh := congrArg e hx
    simpa only [he.map_rowAt hA0 hM0, he.map_natCast] using hh
  exact ⟨by simpa only [Nat.cast_zero] using ht 0 h (by simpa only [Nat.cast_zero] using hv.1),
    by simpa only [Nat.cast_one] using ht 1 L (by simpa only [Nat.cast_one] using hv.2.1), ht 2 F hv.2.2.1,
    ht 3 d₁ hv.2.2.2.1, ht 4 d₂ hv.2.2.2.2.1, ht 5 d₃ hv.2.2.2.2.2⟩

end Pigeonhole_Principle.GroundTriples
