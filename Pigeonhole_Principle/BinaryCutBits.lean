module

public import Pigeonhole_Principle.BitmaskFunction
public import Pigeonhole_Principle.InjectiveCodedImages
public import Pigeonhole_Principle.CardinalPartitions

@[expose] public section

namespace Pigeonhole_Principle.BinaryCut

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_bit_flip (hI0 : ModelsISigma 0 M ∅) (s u : M) :
    ∃ f : M → M, Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) ∧
      (∀ j, f j < exp2 s) ∧
      (∀ j i, i < s → (bitM (f j) i = 1 ↔
        (i = u ∧ bitM j i ≠ 1) ∨ (i ≠ u ∧ bitM j i = 1))) ∧
      ∀ j < exp2 s, f (f j) = j := by
  have heq : Delta0Definable (fun v : Fin 2 → M ↦ v 1 = u) :=
    (Delta0Function.var 1).eq (.const u)
  have hbit : Delta0Definable (fun v : Fin 2 → M ↦ bitM (v 0) (v 1) = 1) :=
    (Delta0Function.bit hI0 (.var 0) (.var 1)).eq (.const 1)
  obtain ⟨g, hg, hgb, hgs⟩ :=
    ((heq.and hbit.not).or (heq.not.and hbit)).exists_bitmask_function hI0 s
  let f : M → M := fun j ↦ g ![j]
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) := by
    refine hg.congr ?_
    intro v
    congr 1
    ext i
    fin_cases i
    rfl
  have hspec (j i : M) (hi : i < s) : bitM (f j) i = 1 ↔
      (i = u ∧ bitM j i ≠ 1) ∨ (i ≠ u ∧ bitM j i = 1) := by
    have hvec : Fin.snoc ![j] i = ![j, i] := by
      ext k
      fin_cases k <;> rfl
    simpa only [hvec, Matrix.cons_val_zero, Matrix.cons_val_one] using hgs ![j] i hi
  refine ⟨f, hf, fun j ↦ hgb ![j], hspec, fun j hj ↦ ?_⟩
  apply bitmask_ext hI0 (hgb ![f j]) hj
  intro i hi
  apply bitM_eq_of_one_iff hI0
  simp only [ne_eq] at hspec ⊢
  rw [hspec (f j) i hi, hspec j i hi]
  by_cases hiu : i = u <;> simp [hiu]

theorem flip_agreement_iff (hI0 : ModelsISigma 0 M ∅)
    {s u v : M} (hu : u < s) (hv : v < s) (hne : u ≠ v)
    {f : M → M}
    (hspec : ∀ j i, i < s → (bitM (f j) i = 1 ↔
      (i = u ∧ bitM j i ≠ 1) ∨ (i ≠ u ∧ bitM j i = 1))) (j : M) :
    (bitM (f j) u = bitM (f j) v) ↔ bitM j u ≠ bitM j v := by
  have hut : bitM (f j) u = 1 ↔ bitM j u ≠ 1 := by
    simpa [ne_eq] using hspec j u hu
  have hvt : bitM (f j) v = bitM j v := by
    apply bitM_eq_of_one_iff hI0
    simpa [Ne.symm hne] using hspec j v hv
  rw [hvt]
  rcases bitM_eq_zero_or_one hI0 j u with hu0 | hu1
  · have hfu : bitM (f j) u = 1 := hut.mpr (by simp [hu0])
    rcases bitM_eq_zero_or_one hI0 j v with hv0 | hv1 <;> simp [*]
  · have hfu : bitM (f j) u = 0 :=
      (bitM_eq_zero_or_one hI0 (f j) u).resolve_right (fun h1 ↦ (hut.mp h1) hu1)
    rcases bitM_eq_zero_or_one hI0 j v with hv0 | hv1 <;> simp [*]

theorem agreement_card_double (hI0 : ModelsISigma 0 M ∅)
    {s u v A : M} (hu : u < s) (hv : v < s) (hne : u ≠ v)
    (hA : ∀ j < exp2 s, bitM A j = 1 ↔ bitM j u = bitM j v) :
    2 * cardMask (exp2 s) A = exp2 s := by
  have hp : Delta0Definable (fun w : Fin 1 → M ↦ bitM (w 0) u ≠ bitM (w 0) v) :=
    ((Delta0Function.bit hI0 (.var 0) (.const u)).eq
      (Delta0Function.bit hI0 (.var 0) (.const v))).not
  obtain ⟨D, _hD, hDs⟩ := hp.exists_bitmask hI0 (exp2 s)
  simp only [Matrix.cons_val_zero] at hDs
  obtain ⟨f, hf, hbound, hspec, hinvol⟩ := exists_bit_flip hI0 s u
  have hflip := flip_agreement_iff hI0 hu hv hne hspec
  have hcard : cardMask (exp2 s) D = cardMask (exp2 s) A := by
    apply cardMask_definable_injective_image hI0 (exp2 s) A (exp2 s) D f hf
    · exact fun j _ _ ↦ hbound j
    · intro i hi _ j hj _ hij
      have h := congrArg f hij
      rwa [hinvol i hi, hinvol j hj] at h
    · intro j hj
      rw [hDs j hj]
      constructor
      · intro hne'
        exact ⟨f j, hbound j, (hA _ (hbound j)).mpr ((hflip j).mpr hne'), hinvol j hj⟩
      · rintro ⟨i, hi, hAi, hfi⟩ heq
        have heq' : bitM (f i) u = bitM (f i) v := by simpa only [hfi] using heq
        exact (hflip i).mp heq' ((hA i hi).mp hAi)
  obtain ⟨F, _, hFcard, hFs⟩ := exists_full_mask hI0 (exp2 s)
  have hpart : cardMask (exp2 s) A + cardMask (exp2 s) D = exp2 s := by
    refine (cardMask_partition hI0 (exp2 s) F A D ?_).trans hFcard
    intro j hj
    have hcomp : bitM D j = 1 ↔ bitM A j ≠ 1 :=
      (hDs j hj).trans (not_congr (hA j hj)).symm
    rw [hFs j hj]
    rcases bitM_eq_zero_or_one hI0 A j with ha0 | ha1 <;>
      rcases bitM_eq_zero_or_one hI0 D j with hd0 | hd1 <;> simp_all
  simpa only [hcard, two_mul] using hpart

end Pigeonhole_Principle.BinaryCut
