module

public import Pigeonhole_Principle.RobustPairFamilies
public import Pigeonhole_Principle.CodedImageMasks

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M]
    {hI1 : ModelsFirstOrderISigma 1 M} {e : A → M} {δ p : M} {Φ : FOFormula 3}

theorem RobustIn.reservoir_requirement (hrob : RobustIn hI1 e δ Φ p)
    {k : ℕ} (he : IsSigmaElementary k e) (hA0 : ModelsISigma 0 A ∅)
    (h : ℕ) (L l V w : A)
    (hwidth : RobustWidths hI1 δ (h : M) (e L) (e l))
    (hw : 2 ≤ e w) (hV : towerM hI1 δ (e w) ≤ e V)
    (y Y F : M) (hYcard : cardMask y Y = e V) :
    ∃ Y' < exp2 y, cardMask y Y' = e w ∧ MaskSubset y Y' Y ∧
      ∃ W Z : M, Selection (h : M) (e L) W (e l) ∧
        ∀ u v : M, u < v → v < y → bitM Y' u = 1 → bitM Y' v = 1 →
          ArrayWitnessList Φ p (h : M) (e L) W
            (rowAt F (mPair u v)) (rowAt Z (mPair u v)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  obtain ⟨c, _hc, hentry, hinc⟩ := exists_coded_enumeration hI0 y Y (e V) hYcard.ge
  let f : M → M := fun j ↦ seqAt y c j
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
    .seq hI0 (.const y) (.const c) (.var 0)
  obtain ⟨W₀, W, g, _hW₀, hW₀card, hW, hg, hfamily⟩ :=
    hrob.pair_family he hA0 h L l V w hwidth hw hV F f hf
  obtain ⟨Y', hY', hY'card, hY'bits⟩ := exists_injective_image_mask hI0 (e V) W₀ y f hf
    (fun j hj _ ↦ (hentry j hj).1) (by
      intro i hi _ j hj _ heq
      have hr := congrArg (fun z ↦ cardMask z Y) heq
      rw [(hentry i hi).2.2, (hentry j hj).2.2] at hr
      exact hr)
  let inverse : (Fin 1 → M) → M := fun v ↦
    mPair (cardMask (mUnpair1 (v 0)) Y) (cardMask (mUnpair2 (v 0)) Y)
  have hinverse : Delta0Function inverse := .pair hI0
    (.card hI0 (.unpairLeft hI0 (.var 0)) (.const Y))
    (.card hI0 (.unpairRight hI0 (.var 0)) (.const Y))
  have hslice : Delta0Function (fun v : Fin 1 → M ↦ g ![inverse v]) := by
    exact (hg.comp ![inverse] (by intro i; fin_cases i; exact hinverse)).congr
      (fun v ↦ by congr 1; ext i; fin_cases i; rfl)
  obtain ⟨Z, hZ⟩ := hslice.exists_packed_row hI0 (pairIndexBound y)
  refine ⟨Y', hY', hY'card.trans hW₀card, ?_, W, Z, hW, ?_⟩
  · intro x hx hbit
    obtain ⟨j, hj, _hjW, rfl⟩ := (hY'bits x hx).mp hbit
    exact (hentry j hj).2.1
  · intro u v huv hv huY hvY
    have hu : u < y := huv.trans hv
    obtain ⟨i, hi, hiW, hiu⟩ := (hY'bits u hu).mp huY
    obtain ⟨j, hj, hjW, hjv⟩ := (hY'bits v hv).mp hvY
    have hij : i < j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hlt
      · exact (ne_of_lt huv (hiu.symm.trans (heq ▸ hjv))).elim
      · have h := hinc j i hgt hi
        change f j < f i at h
        rw [hiu, hjv] at h
        exact (lt_asymm huv h).elim
    have hrow : rowAt Z (mPair u v) = g ![mPair i j] := by
      rw [hZ _ (mPair_lt_pairIndexBound hI0 hu.le hv.le)]
      dsimp only [inverse, Matrix.cons_val_zero]
      rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0, ← hiu, ← hjv,
        (hentry i hi).2.2, (hentry j hj).2.2]
    have hresult := hfamily i j hij hj hiW hjW
    rw [hiu, hjv] at hresult
    rw [hrow]
    exact hresult

end Pigeonhole_Principle
