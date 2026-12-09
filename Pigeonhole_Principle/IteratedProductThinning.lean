module

public import Pigeonhole_Principle.ThinningTowerShift

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

def ProductThinningAt (hI1 : ModelsFirstOrderISigma 1 M) (h : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ G : ProductFamily h M, (∀ c, Delta0Function (G c)) →
  ∀ B V l : Fin h → M, ∀ η : M, (∀ m : ℕ, (m : M) < η) →
  (∀ j, V j < exp2 (B j)) →
  (∀ j, cardMask (B j) (V j) = towerM hI1 η (l j)) →
  ∀ d : M, 3 ≤ d → ProductMaps G (k : M) B V d →
  ∃ W : Fin h → M, (∀ j, W j < exp2 (B j)) ∧
    (∀ j, cardMask (B j) (W j) = towerM hI1 (subM η ((12 * h : ℕ) : M)) (l j)) ∧
    BoxSubset B W V ∧ ProductCliqueBound G (k : M) B W d ((3 * 6 ^ h * k : ℕ) : M)

theorem productThinningAt_zero (hI1 : ModelsFirstOrderISigma 1 M) :
    ProductThinningAt hI1 0 := by
  intro k hk G _hG B V _l _η _hη hV _hcard d _hd _hmaps
  refine ⟨V, hV, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  simpa only [pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat] using
    productCliqueBound_zero hI0 k hk G B V d

theorem thin_product_succ_ordered (hI1 : ModelsFirstOrderISigma 1 M) (h : ℕ)
    (ih : ProductThinningAt hI1 h) (k : ℕ) (hk : 1 ≤ k)
    (G : ProductFamily (h + 1) M) (hG : ∀ c, Delta0Function (G c))
    (B V l : Fin (h + 1) → M) (η : M) (hη : ∀ m : ℕ, (m : M) < η)
    (_hV : ∀ j, V j < exp2 (B j))
    (hcard : ∀ j, cardMask (B j) (V j) = towerM hI1 η (l j))
    (d : M) (hd : 3 ≤ d) (hmaps : ProductMaps G (k : M) B V d)
    (hmax : ∀ j, l j ≤ l 0) :
    ∃ W : Fin (h + 1) → M, (∀ j, W j < exp2 (B j)) ∧
      (∀ j, cardMask (B j) (W j) =
        towerM hI1 (subM η ((12 * (h + 1) : ℕ) : M)) (l j)) ∧
      BoxSubset B W V ∧
      ProductCliqueBound G (k : M) B W d ((3 * 6 ^ (h + 1) * k : ℕ) : M) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  let η' : M := subM η 12
  have hη' : ∀ m : ℕ, (m : M) < η' := by
    simpa only [Nat.cast_ofNat] using nonstandard_sub_nat hη 12
  let Bt : Fin h → M := fun j ↦ B j.succ
  let lt : Fin h → M := fun j ↦ l j.succ
  have htail : ∀ j : Fin h, ∃ U < exp2 (Bt j),
      cardMask (Bt j) U = towerM hI1 η' (lt j) ∧
      maskSet (Bt j) U ⊆ maskSet (Bt j) (V j.succ) := by
    intro j
    have hn : towerM hI1 η' (lt j) ≤ cardMask (Bt j) (V j.succ) := by
      rw [hcard j.succ]
      exact towerM_mono_height hI1 (subM_le _ _) _
    obtain ⟨U, hU, hc, hs⟩ := BalancedSubset.exists_submask_card hI0 _ _ _ hn
    exact ⟨U, hU, hc, fun _ hx ↦ ⟨hx.1, hs _ hx.1 hx.2⟩⟩
  choose Vt hVt hct hst using htail
  let t : M := towerM hI1 η' (l 0)
  have ht : ∀ m : ℕ, (m : M) < t :=
    fun m ↦ (hη' m).trans_le (height_le_towerM hI1 η' (l 0))
  have hctle : ∀ j, cardMask (Bt j) (Vt j) ≤ t := by
    intro j
    rw [hct]
    exact towerM_mono_initial hI1 η' (hmax j.succ)
  have hhead : towerM hI1 12 t ≤ cardMask (B 0) (V 0) := by
    rw [hcard 0]
    exact (tower_shift_nat hI1 hη 12 (l 0)).le
  have hB : Fin.cons (B 0) Bt = B := by
    funext j
    cases j using Fin.cases <;> rfl
  have hVm : BoxSubset B (Fin.cons (V 0) Vt) V := by
    intro j
    cases j using Fin.cases with
    | zero => exact Set.Subset.refl _
    | succ j => exact hst j
  have hmaps' : ProductMaps G (k : M) (Fin.cons (B 0) Bt) (Fin.cons (V 0) Vt) d := by
    rw [hB]
    exact hmaps.mono hVm
  obtain ⟨W₀, hW₀, hcW₀, hsW₀, G', hG', hmapsG', htransfer⟩ :=
    thin_one_level hI1 k (B 0) (V 0) t d Bt Vt G hG hd hmaps' ht hctle hhead
  have hk' : 1 ≤ 6 * k := by omega
  have hmapsG'' : ProductMaps G' ((6 * k : ℕ) : M) Bt Vt d := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmapsG'
  obtain ⟨Wt, hWt, hcWt, hsWt, hbound⟩ := ih (6 * k) hk' G' hG' Bt Vt lt η'
    hη' hVt hct d hd hmapsG''
  have hsmall : towerM hI1 (subM η' ((12 * h : ℕ) : M)) (l 0) ≤ cardMask (B 0) W₀ := by
    rw [hcW₀]
    exact towerM_mono_height hI1 (subM_le _ _) _
  obtain ⟨Whead, hWh, hcWh, hsWh⟩ := BalancedSubset.exists_submask_card hI0 _ _ _ hsmall
  have hsWh' : maskSet (B 0) Whead ⊆ maskSet (B 0) W₀ :=
    fun _ hx ↦ ⟨hx.1, hsWh _ hx.1 hx.2⟩
  have hheight : subM η' ((12 * h : ℕ) : M) = subM η ((12 * (h + 1) : ℕ) : M) :=
    thinning_height_succ hη h
  have hboundeq : (3 * 6 ^ h * (6 * k) : ℕ) = 3 * 6 ^ (h + 1) * k := by
    rw [pow_succ]
    ring
  let W : Fin (h + 1) → M := Fin.cons Whead Wt
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact hWh
    | succ j => exact hWt j
  · intro j
    cases j using Fin.cases with
    | zero => simpa only [W, Fin.cons_zero, hheight] using hcWh
    | succ j => simpa only [W, Fin.cons_succ, lt, Bt, hheight] using hcWt j
  · intro j
    cases j using Fin.cases with
    | zero => exact hsWh'.trans hsW₀
    | succ j => exact (hsWt j).trans (hst j)
  · intro H hH hc
    by_cases hsmallcard : cardMask d H ≤ 2
    · exact hsmallcard.trans ((by norm_num : (2 : M) ≤ 3).trans
        (thinning_bound_ge_three (h + 1) k hk))
    · have hc3 : 3 ≤ cardMask d H := by
        have hh : (2 : M) + 1 ≤ cardMask d H := add_one_le_iff.mpr (lt_of_not_ge hsmallcard)
        simpa only [show (2 : M) + 1 = 3 by norm_num] using hh
      have hclarge : ProductImageClique G (k : M) (Fin.cons (B 0) Bt)
          (Fin.cons W₀ Wt) (maskSet d H) := by
        rw [hB]
        apply hc.mono
        intro j
        cases j using Fin.cases with
        | zero => exact hsWh'
        | succ j => exact Set.Subset.refl _
      obtain ⟨H', hH', hcH', hclique'⟩ := htransfer Wt hsWt H hc3 hclarge
      have hclique'' : ProductImageClique G' ((6 * k : ℕ) : M) Bt Wt (maskSet d H') := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hclique'
      rw [← hcH']
      simpa only [hboundeq] using hbound H' hH' hclique''

theorem productThinningAt_succ (hI1 : ModelsFirstOrderISigma 1 M) (h : ℕ)
    (ih : ProductThinningAt hI1 h) : ProductThinningAt hI1 (h + 1) := by
  classical
  intro k hk G hG B V l η hη hV hcard d hd hmaps
  obtain ⟨jmax, _hj, hjmax⟩ := Finset.exists_max_image Finset.univ l
    (show (Finset.univ : Finset (Fin (h + 1))).Nonempty from ⟨0, Finset.mem_univ _⟩)
  let e : Fin (h + 1) ≃ Fin (h + 1) := Equiv.swap 0 jmax
  have he : e 0 = jmax := Equiv.swap_apply_left 0 jmax
  have hmax : ∀ j, (l ∘ e) j ≤ (l ∘ e) 0 := by
    intro j
    simp only [Function.comp_apply, he]
    exact hjmax _ (Finset.mem_univ _)
  obtain ⟨W', hW', hcW', hsW', hbW'⟩ := thin_product_succ_ordered hI1 h ih k hk
    (permuteFamily G e) (delta0_permuteFamily G e hG) (B ∘ e) (V ∘ e) (l ∘ e) η hη
    (fun j ↦ hV (e j)) (fun j ↦ hcard (e j)) d hd (hmaps.permute e) hmax
  let W : Fin (h + 1) → M := W' ∘ e.symm
  have hWe : W ∘ e = W' := by
    funext j
    simp only [W, Function.comp_apply, Equiv.symm_apply_apply]
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [W, Function.comp_apply, Equiv.apply_symm_apply] using hW' (e.symm j)
  · intro j
    simpa only [W, Function.comp_apply, Equiv.apply_symm_apply] using hcW' (e.symm j)
  · intro j
    simpa only [W, Function.comp_apply, Equiv.apply_symm_apply] using hsW' (e.symm j)
  · apply (productCliqueBound_permute_iff G e (k : M) B W d _).mp
    rw [hWe]
    exact hbW'

theorem thinning_product_families (hI1 : ModelsFirstOrderISigma 1 M) (h : ℕ) :
    ProductThinningAt hI1 h := by
  induction h with
  | zero => exact productThinningAt_zero hI1
  | succ h ih => exact productThinningAt_succ hI1 h ih

end Pigeonhole_Principle.Thinning
