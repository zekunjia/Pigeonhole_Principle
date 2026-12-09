module

public import Pigeonhole_Principle.InjectiveCodedImages
public import Pigeonhole_Principle.IndicatorWeights
public import Pigeonhole_Principle.WeightedConcentration
public import Pigeonhole_Principle.CardinalPartitions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

namespace WitnessSystem

theorem Concentrated.coded_sequence
    {S : WitnessSystem n M} (hS : S.Concentrated)
    (hI0 : ModelsISigma 0 M ∅) (K t g : M) (hg : 0 < g)
    (hmem : ∀ j < g, S.Mem (seqAt K t j))
    (hinj : ∀ i < g, ∀ j < g, seqAt K t i = seqAt K t j → i = j)
    (k : ℕ) (hk : 0 < k) :
    ∃ W D R : M, D < exp2 g ∧ R < exp2 g ∧
      (∀ j < g, bitM D j = 1 ↔ ∃ z < W, S.Rel (seqAt K t j) z) ∧
      (∀ j < g, bitM R j = 1 ↔ ¬ ∃ z < W, S.Rel (seqAt K t j) z) ∧
      cardMask g D + cardMask g R = g ∧
      (k : M) * cardMask g R < g := by
  have hImageDef : Delta0Definable (fun v : Fin 1 → M ↦
      ∃ j < g, seqAt K t j = v 0) :=
    ((Delta0Function.seq hI0 (.const K) (.const t) (.var 1)).eq
      (.var 0)).bounded_ex (.const g)
  obtain ⟨H, _hH, hHs⟩ := hImageDef.exists_bitmask hI0 S.bound
  simp only [Matrix.cons_val_zero] at hHs
  have hsub : MaskSubset S.bound H S.code := by
    intro x hx hbit
    obtain ⟨j, hj, hjx⟩ := (hHs x hx).mp hbit
    rw [← hjx]
    exact (hmem j hj).2
  have hcard : cardMask S.bound H = g :=
    cardMask_injective_coded_image hI0 S.bound H K t g
      (fun j hj ↦ (hmem j hj).1) hinj hHs
  obtain ⟨μ, hμ, hnorm⟩ := CodedWeight.exists_indicator hI0 S.bound S.code H hsub
  have hnormg : μ.norm = g := hnorm.trans hcard
  have hμpos : 0 < μ.norm := hnormg ▸ hg
  obtain ⟨W, E, hE, hsmall⟩ := hS μ hμpos k hk
  rw [hnormg] at hsmall
  let f : M → M := fun j ↦ mPair (seqAt K t j) 0
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
    Delta0Function.pair hI0
      (Delta0Function.seq hI0 (.const K) (.const t) (.var 0)) (.const 0)
  have hfcopy (j : M) (hj : j < g) :
      f j < μ.copyBound ∧ bitM μ.copies (f j) = 1 := by
    have hx := hmem j hj
    have hval : μ.value (seqAt K t j) = 1 := by
      rw [hμ _ hx.1]
      exact (hHs _ hx.1).mpr ⟨j, hj, rfl⟩
    exact μ.pair_mem hI0 hx.1 hx.2 (by rw [hval]; exact zero_lt_one)
  have hRDef : Delta0Definable (fun v : Fin 1 → M ↦ bitM E (f (v 0)) = 1) :=
    (Delta0Function.bit hI0 (.const E) hf).eq (.const 1)
  obtain ⟨R, hR, hRs⟩ := hRDef.exists_bitmask hI0 g
  simp only [Matrix.cons_val_zero] at hRs
  have hRiff (j : M) (hj : j < g) :
      bitM R j = 1 ↔ ¬ ∃ z < W, S.Rel (seqAt K t j) z := by
    rw [hRs j hj, hE.2 (f j) (hfcopy j hj).1]
    simp only [f, mUnpair1_mPair hI0]
    exact and_iff_right (hfcopy j hj).2
  have himage : ∀ p < μ.copyBound, bitM E p = 1 ↔
      ∃ j < g, bitM R j = 1 ∧ f j = p := by
    intro p hp
    constructor
    · intro hep
      have hcp := ((hE.2 p hp).mp hep).1
      obtain ⟨x, hx, hHx, hxp⟩ :=
        (μ.copies_iff_indicator hI0 hsub hμ p hp).mp hcp
      obtain ⟨j, hj, hjx⟩ := (hHs x hx).mp hHx
      have hfp : f j = p := by dsimp [f]; rw [hjx, hxp]
      exact ⟨j, hj, (hRs j hj).mpr (hfp.symm ▸ hep), hfp⟩
    · rintro ⟨j, hj, hRj, hfp⟩
      exact hfp ▸ (hRs j hj).mp hRj
  have hmass : cardMask μ.copyBound E = cardMask g R := by
    apply cardMask_definable_injective_image hI0 g R μ.copyBound E f hf
    · intro j hj _
      exact (hfcopy j hj).1
    · intro i hi _ j hj _ heq
      exact hinj i hi j hj (mPair_injective hI0 heq).1
    · exact himage
  have hDDef : Delta0Definable (fun v : Fin 1 → M ↦ ¬ bitM R (v 0) = 1) :=
    ((Delta0Function.bit hI0 (.const R) (.var 0)).eq (.const 1)).not
  obtain ⟨D, hD, hDs⟩ := hDDef.exists_bitmask hI0 g
  simp only [Matrix.cons_val_zero] at hDs
  have hDiff (j : M) (hj : j < g) :
      bitM D j = 1 ↔ ∃ z < W, S.Rel (seqAt K t j) z := by
    rw [hDs j hj, hRiff j hj]
    exact not_not
  obtain ⟨F, _hF, hFc, hFs⟩ := exists_full_mask hI0 g
  have hpart : cardMask g D + cardMask g R = g := by
    refine Eq.trans ?_ hFc
    apply cardMask_partition hI0 g F D R
    intro j hj
    rw [hFs j hj]
    rcases bitM_eq_zero_or_one hI0 R j with hr0 | hr1
    · have hd1 : bitM D j = 1 := (hDs j hj).mpr (by rw [hr0]; exact zero_ne_one)
      rw [hd1, hr0, add_zero]
    · have hd0 : bitM D j = 0 := by
        rcases bitM_eq_zero_or_one hI0 D j with hd0 | hd1
        · exact hd0
        · exact ((hDs j hj).mp hd1 hr1).elim
      rw [hd0, hr1, zero_add]
  refine ⟨W, D, R, hD, hR, hDiff, hRiff, hpart, ?_⟩
  rwa [hmass] at hsmall

end WitnessSystem

end Pigeonhole_Principle
