module

public import Pigeonhole_Principle.ThinningPackedProducts

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith Thinning

variable {M : Type*} [ExpArith M]

theorem thinning_packed_families (hI1 : ModelsFirstOrderISigma 1 M)
    (h k : ℕ) (hk : 1 ≤ k) (η : M) (hη : ∀ m : ℕ, (m : M) < η)
    (L V l F d : M) (hd : 3 ≤ d)
    (hV : ∀ j < (h : M), rowAt V j < exp2 (rowAt L j))
    (hcard : ∀ j < (h : M), cardMask (rowAt L j) (rowAt V j) = towerM hI1 η (rowAt l j))
    (hF : ProductTripleMaps (h : M) L V (k : M) F d) :
    ∃ W : M,
      (∀ j < (h : M), rowAt W j < exp2 (rowAt L j) ∧
        cardMask (rowAt L j) (rowAt W j) =
          towerM hI1 (subM η ((12 * h : ℕ) : M)) (rowAt l j)) ∧
      SelectionRefines (h : M) L W V ∧
      ∃ R : M, TripleSet d R ∧
        (∀ τ < tripleIndexBound d, bitM R τ = 1 ↔ ProductTripleImage (h : M) L W (k : M) F τ) ∧
        CliqueBound d R ((3 * 6 ^ h * k : ℕ) : M) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨w, hw, hcw, hsw, hbw⟩ := thinning_product_families hI1 h k hk
    (packedProductFamily h L F) (delta0_packedProductFamily hI0 h L F)
    (standardRow h L) (standardRow h V) (standardRow h l) η hη
    (fun j ↦ hV (j.val : M) (natCast_strictMono j.isLt))
    (fun j ↦ hcard (j.val : M) (natCast_strictMono j.isLt)) d hd
    (packedProductFamily_maps hI0 L V (k : M) F d hF)
  obtain ⟨W, hW⟩ := exists_standard_row hI0 w
  have hWe (j : Fin h) : rowAt W (j.val : M) = w j := congrFun hW j
  have href : SelectionRefines (h : M) L W V := by
    intro j hj x hx hbit
    obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
    rw [hWe] at hbit
    exact (hsw i ⟨hx, hbit⟩).2
  have hFW : ProductTripleMaps (h : M) L W (k : M) F d :=
    fun i hi π hπ ↦ hF i hi π (hπ.mono href)
  obtain ⟨R, hR, hbits⟩ := exists_productTripleImage_mask hI0 (h : M) L W (k : M) F d hFW
  refine ⟨W, ?_, href, R, hR, hbits, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
    rw [hWe]
    exact ⟨hw i, hcw i⟩
  · intro H hH hclique
    have hc := packedProductFamily_clique hI0 L W (k : M) F d H R
      (fun τ hτ ↦ (hbits τ hτ).mp) hclique
    rw [hW] at hc
    exact hbw H hH hc

/-- For k maps from a product of h sets of pairs to triples, the factors can be thinned by 12h
tower iterations so that every coded clique in the combined image has size at most 3 · 6ʰ
· k. -/
theorem exists_product_thinning_with_clique_bound (hI1 : ModelsFirstOrderISigma 1 M)
    (h k : ℕ) (hk : 1 ≤ k) (η : M) (hη : ∀ m : ℕ, (m : M) < η)
    (L V l u u' F d : M) (hd : 3 ≤ d)
    (hV : Selection (h : M) L V u)
    (hu : ∀ j < (h : M), rowAt u j = towerM hI1 η (rowAt l j))
    (hu' : ∀ j < (h : M), rowAt u' j =
      towerM hI1 (subM η ((12 * h : ℕ) : M)) (rowAt l j))
    (hF : ProductTripleMaps (h : M) L V (k : M) F d) :
    ∃ W : M, Selection (h : M) L W u' ∧ SelectionRefines (h : M) L W V ∧
      ∃ R : M, TripleSet d R ∧
        (∀ τ < tripleIndexBound d, bitM R τ = 1 ↔ ProductTripleImage (h : M) L W (k : M) F τ) ∧
        CliqueBound d R ((3 * 6 ^ h * k : ℕ) : M) := by
  obtain ⟨W, hW, href, R, hR, hbits, hbound⟩ := thinning_packed_families hI1 h k hk
    η hη L V l F d hd (fun j hj ↦ (hV j hj).1)
    (fun j hj ↦ (hV j hj).2.trans (hu j hj)) hF
  exact ⟨W, fun j hj ↦ ⟨(hW j hj).1, (hW j hj).2.trans (hu' j hj).symm⟩,
    href, R, hR, hbits, hbound⟩

end Pigeonhole_Principle
