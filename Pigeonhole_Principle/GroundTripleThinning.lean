module

public import Pigeonhole_Principle.CodedProductThinning
public import Pigeonhole_Principle.GroundTriplePhase
public import Pigeonhole_Principle.CertifiedTableExactness

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith Thinning

universe u

variable {M : Type u} [ExpArith M]

theorem exists_standard_tower_row (hI1 : ModelsFirstOrderISigma 1 M)
    (h : ℕ) (η l : M) :
    ∃ a : M, ∀ j < (h : M), rowAt a j = towerM hI1 η (rowAt l j) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨a, ha⟩ := exists_standard_row hI0
    (fun j : Fin h ↦ towerM hI1 η (rowAt l (j.val : M)))
  refine ⟨a, fun j hj ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
  exact congrFun ha i

theorem cliqueBound_restrict_vertices (hI0 : ModelsISigma 0 M ∅)
    {E d R Q C : M} (hEd : E ≤ d) (hR : CliqueBound d R C)
    (hQR : ∀ x < E, ∀ y < E, ∀ z < E, x < y → y < z →
      bitM Q (tripleCode x y z) = 1 → bitM R (tripleCode x y z) = 1) :
    CliqueBound E Q C := by
  intro H hH hcl
  have hHd : H < exp2 d := hH.trans_le (exp2_mono hEd)
  have hcld : IsTripleClique d R H := by
    intro x _hx y _hy z _hz hxy hyz hHx hHy hHz
    have hxE := lt_bound_of_bitM_one hH hHx
    have hyE := lt_bound_of_bitM_one hH hHy
    have hzE := lt_bound_of_bitM_one hH hHz
    exact hQR x hxE y hyE z hzE hxy hyz (hcl x hxE y hyE z hzE hxy hyz hHx hHy hHz)
  exact (cardMask_mono_endpoint hI0 H hEd).trans (hR H hHd hcld)

theorem thin_success_of_tower_gap (hI1 : ModelsFirstOrderISigma 1 M)
    (h : ℕ) (η η' : M) (hη : ∀ m : ℕ, (m : M) < η)
    (hgap : η' + ((12 * h : ℕ) : M) ≤ η)
    (L V l a a' F E e : M)
    (hV : Selection (h : M) L V a)
    (hlarge : ∀ j < (h : M), towerM hI1 η (rowAt l j) ≤ rowAt a j)
    (htarget : ∀ j < (h : M), rowAt a' j = towerM hI1 η' (rowAt l j))
    (hF : ∀ π : M, SelectedPairProduct (h : M) L V π → TripleBelow (E + 3) (rowAt F π))
    (he : ((3 * 6 ^ h : ℕ) : M) ≤ e) :
    ThinSuccess (h : M) L a' V F E e := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨b, hb⟩ := exists_standard_tower_row hI1 h η l
  obtain ⟨b', hb'⟩ := exists_standard_tower_row hI1 h (subM η ((12 * h : ℕ) : M)) l
  obtain ⟨V₀, hV₀, hV₀V⟩ := hV.exists_shrink hI0 (l' := b) (fun j hj ↦ by
    rw [hb j hj]
    exact hlarge j hj)
  obtain ⟨F', hF'⟩ := exists_row_zero hI0 F
  have hmaps : ProductTripleMaps (h : M) L V₀ 1 F' (E + 3) := by
    intro i hi π hπ
    have hi0 : i = 0 := by
      apply le_antisymm _ zero_le
      apply lt_add_one_iff.mp
      simpa only [zero_add] using hi
    rw [hi0, hF']
    exact hF π (hπ.mono hV₀V)
  obtain ⟨W₀, hW₀, hW₀V₀, R, _hR, hbits, hbound⟩ := exists_product_thinning_with_clique_bound hI1 h 1 (by omega)
    η hη L V₀ l b b' F' (E + 3) (show 3 ≤ E + 3 from le_add_self) hV₀ hb hb' (by simpa only [Nat.cast_one] using hmaps)
  have hgap' : η' ≤ subM η ((12 * h : ℕ) : M) := by
    have hloss : ((12 * h : ℕ) : M) ≤ η := le_add_self.trans hgap
    rw [← subM_add_cancel hloss] at hgap
    exact (add_le_add_iff_right _).mp hgap
  obtain ⟨W, hW, hWW₀⟩ := hW₀.exists_shrink hI0 (l' := a') (fun j hj ↦ by
    rw [htarget j hj, hb' j hj]
    exact towerM_mono_height hI1 hgap' _)
  have hWV : SelectionRefines (h : M) L W V := hWW₀.trans (hW₀V₀.trans hV₀V)
  apply thinChoice_success_of_selection hI0 hW hWV
  apply CliqueBound.mono_bound (C := ((3 * 6 ^ h : ℕ) : M)) _ he
  have hbound' : CliqueBound (E + 3) R ((3 * 6 ^ h : ℕ) : M) := by
    simpa only [mul_one] using hbound
  apply cliqueBound_restrict_vertices hI0 (show E ≤ E + 3 from le_self_add) hbound'
  intro x hx y hy z hz _hxy _hyz hbit
  have hτE := tripleCode_lt_bound hI0 hx.le hy.le hz.le
  obtain ⟨_ht, π, hbπ, hsπ, heπ⟩ := (imageMask_bit hI0 _ _ _ _ _ _ hτE).mp hbit
  have hτd := tripleCode_lt_bound hI0
    (hx.le.trans (show E ≤ E + 3 from le_self_add))
    (hy.le.trans (show E ≤ E + 3 from le_self_add))
    (hz.le.trans (show E ≤ E + 3 from le_self_add))
  apply (hbits _ hτd).mpr
  refine ⟨0, by norm_num, π, hbπ, hsπ.mono hWW₀, ?_⟩
  rw [hF']
  exact heπ

theorem thin_success_of_tower_phase (hI1 : ModelsFirstOrderISigma 1 M)
    (h r : ℕ) (e₀ : M) (he₀ : ∀ m : ℕ, (m : M) < e₀)
    (hloss : ((12 * h : ℕ) : M) ≤ e₀)
    (L V l a a' F E : M)
    (hV : Selection (h : M) L V a)
    (hlarge : ∀ j < (h : M), towerM hI1 (((r + 1 : ℕ) : M) * e₀) (rowAt l j) ≤ rowAt a j)
    (htarget : ∀ j < (h : M), rowAt a' j = towerM hI1 ((r : M) * e₀) (rowAt l j))
    (hF : ∀ π : M, SelectedPairProduct (h : M) L V π → TripleBelow (E + 3) (rowAt F π))
    (hclique : ((3 * 6 ^ h : ℕ) : M) ≤ e₀) :
    ThinSuccess (h : M) L a' V F E e₀ := by
  have hη : ∀ m : ℕ, (m : M) < ((r + 1 : ℕ) : M) * e₀ := by
    intro m
    apply (he₀ m).trans_le
    rw [Nat.cast_add_one, add_mul, one_mul]
    exact le_add_self
  have hgap : (r : M) * e₀ + ((12 * h : ℕ) : M) ≤ ((r + 1 : ℕ) : M) * e₀ := by
    rw [Nat.cast_add_one, add_mul, one_mul]
    exact add_le_add_right hloss _
  exact thin_success_of_tower_gap hI1 h _ _ hη hgap L V l a a' F E e₀
    hV hlarge htarget hF hclique

end Pigeonhole_Principle.GroundTriples
