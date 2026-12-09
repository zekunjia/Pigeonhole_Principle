module

public import Pigeonhole_Principle.RobustArrays
public import Pigeonhole_Principle.CodedPairProductProjection
public import Pigeonhole_Principle.PackedRowTransfer

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M]
    {hI1 : ModelsFirstOrderISigma 1 M} {e : A → M} {δ p : M} {Φ : FOFormula 3}

theorem RobustIn.pair_family (hrob : RobustIn hI1 e δ Φ p)
    {k : ℕ} (he : IsSigmaElementary k e) (hA0 : ModelsISigma 0 A ∅)
    (h : ℕ) (L l V w : A)
    (hwidth : RobustWidths hI1 δ (h : M) (e L) (e l))
    (hw : 2 ≤ e w) (hV : towerM hI1 δ (e w) ≤ e V)
    (F : M) (f : M → M) (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0))) :
    ∃ W₀ W : M, ∃ g : (Fin 1 → M) → M,
      W₀ < exp2 (e V) ∧ cardMask (e V) W₀ = e w ∧
      Selection (h : M) (e L) W (e l) ∧ Delta0Function g ∧
      ∀ u v : M, u < v → v < e V → bitM W₀ u = 1 → bitM W₀ v = 1 →
        ArrayWitnessList Φ p (h : M) (e L) W
          (rowAt F (mPair (f u) (f v))) (g ![mPair u v]) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨L', hL0, hL⟩ := exists_mapped_row_cons he hA0 hI0 h L V
  obtain ⟨l', hl0, hl⟩ := exists_mapped_row_cons he hA0 hI0 h l w
  have hwidth' : RobustWidths hI1 δ ((h + 1 : ℕ) : M) (e L') (e l') := by
    rw [Nat.cast_add_one]
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simpa only [hL0, hl0] using And.intro hw hV
    · have hjone : 1 ≤ j := by
        simpa only [zero_add] using add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm hj0))
      have hjpred : subM j 1 + 1 = j := subM_add_cancel hjone
      have hjh : subM j 1 < (h : M) := by
        apply (add_lt_add_iff_right 1).mp
        rwa [hjpred]
      rw [← hjpred, hL _ hjh, hl _ hjh]
      exact hwidth _ hjh
  obtain ⟨tail, htail, _htailb, htailv⟩ := exists_pairProduct_tail hI0 (h : M) (e L) (e L') hL
  obtain ⟨cons, hcons, _hconsb, hconsv⟩ := exists_pairProduct_cons hI0 (h : M) (e L) (e L') hL
  let first : (Fin 1 → M) → M := fun v ↦ pairProductEntry (e L') (v 0) 0
  have hfirst : Delta0Function first := .pairProductEntry hI0 (.const _) (.var 0) (.const 0)
  let left : (Fin 1 → M) → M := fun v ↦ f (mUnpair1 (first v))
  let right : (Fin 1 → M) → M := fun v ↦ f (mUnpair2 (first v))
  have hleft : Delta0Function left := hf.comp ![fun v ↦ mUnpair1 (first v)]
    (by intro j; fin_cases j; exact .unpairLeft hI0 hfirst)
  have hright : Delta0Function right := hf.comp ![fun v ↦ mUnpair2 (first v)]
    (by intro j; fin_cases j; exact .unpairRight hI0 hfirst)
  let flat : (Fin 1 → M) → M := fun v ↦ rowAt
    (rowAt F (mPair (left v) (right v))) (tail v)
  have hflat : Delta0Function flat := .rowAt hI0
    (.rowAt hI0 (.const F) (.pair hI0 hleft hright)) htail
  obtain ⟨a, ha⟩ := hflat.exists_packed_row hI0 (pairProductBound ((h : M) + 1) (e L'))
  obtain ⟨W', Z, hW', hZ⟩ := hrob (h + 1) L' l' hwidth' a
  rw [Nat.cast_add_one] at hW' hZ
  obtain ⟨W, hW, hWt⟩ := hW'.tail hI0 hL hl
  have hhpos : (0 : M) < (h : M) + 1 := lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
  have hW0 := hW' 0 hhpos
  rw [hL0, hl0] at hW0
  let slice : (Fin 2 → M) → M := fun v ↦ rowAt Z (cons v)
  have hslice : Delta0Function slice := .rowAt hI0 (.const Z) hcons
  obtain ⟨g₀, hg₀, _hg₀b, hg₀s⟩ := hslice.exists_tabulation hI0 (mUnpair1 Z)
    (pairProductBound (h : M) (e L)) (fun v j _ ↦ rowAt_lt hI0 Z (cons (Fin.snoc v j)))
  let g : (Fin 1 → M) → M := fun v ↦ mPair (mUnpair1 Z) (g₀ v)
  have hg : Delta0Function g := .pair hI0 (.const _) hg₀
  refine ⟨rowAt W' 0, W, g, hW0.1, hW0.2, hW, hg, ?_⟩
  intro u v huv hv huW hvW π hπ
  have hq1 : mUnpair1 (mPair u v) < mUnpair2 (mPair u v) := by
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using huv
  have hq2 : mUnpair2 (mPair u v) < rowAt (e L') 0 := by
    simpa only [mUnpair2_mPair hI0, hL0] using hv
  obtain ⟨hπ', hzero, hrest⟩ := hconsv (mPair u v) π hq1 hq2 hπ.1
  have hselected : SelectedPairProduct ((h : M) + 1) (e L') W' (cons ![mPair u v, π]) :=
    hπ.of_cons hπ' (fun j hj ↦ (hWt j hj).symm) hzero hrest (by
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro huW hvW)
  obtain ⟨htπ, htπs⟩ := htailv _ hπ'
  have htπeq : tail ![cons ![mPair u v, π]] = π :=
    pairProduct_ext hI0 htπ.1 hπ.1.1 (fun j hj ↦ (htπs j hj).trans (hrest j hj))
  have hflatval : rowAt a (cons ![mPair u v, π]) =
      rowAt (rowAt F (mPair (f u) (f v))) π := by
    rw [ha _ hπ'.1]
    dsimp only [flat, left, right, first, Matrix.cons_val_zero]
    rw [hzero, mUnpair1_mPair hI0, mUnpair2_mPair hI0, htπeq]
  have hgval : rowAt (g ![mPair u v]) π = rowAt Z (cons ![mPair u v, π]) := by
    change rowAt (mPair (mUnpair1 Z) (g₀ ![mPair u v])) π = _
    rw [rowAt_pair hI0]
    have hs := hg₀s ![mPair u v] π hπ.1.1
    have hv' : Fin.snoc ![mPair u v] π = ![mPair u v, π] := by
      ext j
      fin_cases j <;> rfl
    simpa only [slice, hv'] using hs
  have hz := hZ _ hselected
  rw [hflatval] at hz
  rw [hgval]
  exact hz

end Pigeonhole_Principle
