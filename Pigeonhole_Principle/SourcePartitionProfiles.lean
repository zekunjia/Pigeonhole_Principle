module

public import Pigeonhole_Principle.PartitionClassRanks
public import Pigeonhole_Principle.InjectiveCodedImages

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

variable {M : Type*} [ExpArith M]

theorem bit_values_eq_iff (hI0 : ModelsISigma 0 M ∅) (A B x y : M) :
    bitM A x = bitM B y ↔ (bitM A x = 1 ↔ bitM B y = 1) := by
  rcases bitM_eq_zero_or_one hI0 A x with h | h <;>
    rcases bitM_eq_zero_or_one hI0 B y with h' | h' <;> simp [h, h']

theorem exists_bitProfiles (hI0 : ModelsISigma 0 M ∅) (L J : M) :
    ∃ f : M → M, Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) ∧
      (∀ x : M, f x < exp2 (cardMask L J)) ∧
      ∀ x y : M, f x = f y ↔
        ∀ j < L, bitM J j = 1 → bitM j x = bitM j y := by
  obtain ⟨e, _he, hentry, _hinc⟩ :=
    exists_coded_enumeration hI0 L J (cardMask L J) le_rfl
  have hcover := coded_enumeration_covers hI0 L J e hentry
  have hpred : Delta0Definable (fun v : Fin 2 → M ↦
      bitM (seqAt L e (v 1)) (v 0) = 1) :=
    (Delta0Function.bit hI0 (.seq hI0 (.const L) (.const e) (.var 1)) (.var 0)).eq
      (.const 1)
  obtain ⟨g, hg, hgb, hgs⟩ := hpred.exists_bitmask_function hI0 (cardMask L J)
  let f : M → M := fun x ↦ g ![x]
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) := by
    refine hg.congr fun v ↦ congrArg g ?_
    ext i
    fin_cases i
    rfl
  have hbits (x i : M) (hi : i < cardMask L J) :
      bitM (f x) i = 1 ↔ bitM (seqAt L e i) x = 1 := hgs ![x] i hi
  refine ⟨f, hf, fun x ↦ hgb ![x], fun x y ↦ ?_⟩
  constructor
  · intro hxy j hj hJj
    obtain ⟨i, hi, hij⟩ := hcover j hj hJj
    apply (bit_values_eq_iff hI0 j j x y).mpr
    rw [← hij, ← hbits x i hi, ← hbits y i hi, hxy]
  · intro hxy
    apply bitmask_ext hI0 (hgb ![x]) (hgb ![y])
    intro i hi
    apply (bit_values_eq_iff hI0 (f x) (f y) i i).mpr
    rw [hbits x i hi, hbits y i hi,
      hxy _ (hentry i hi).1 (hentry i hi).2.1]

theorem cardMask_le_of_delta0_injection (hI0 : ModelsISigma 0 M ∅)
    (a A b : M) (f : M → M)
    (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hbound : ∀ x < a, bitM A x = 1 → f x < b)
    (hinj : ∀ x < a, bitM A x = 1 →
      ∀ y < a, bitM A y = 1 → f x = f y → x = y) :
    cardMask a A ≤ b := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      bitM A (v 1) = 1 ∧ f (v 1) = v 0) :=
    ((Delta0Function.bit hI0 (.const A) (.var 1)).eq (.const 1)).and
      ((hf.comp ![fun v : Fin 2 → M ↦ v 1]
        (by intro i; fin_cases i; exact .var 1)).eq (.var 0))
  obtain ⟨D, _hD, hDs⟩ := (hp.bounded_ex (.const a)).exists_bitmask hI0 b
  have hcard := cardMask_definable_injective_image hI0 a A b D f hf hbound hinj
    (fun z hz ↦ hDs z hz)
  rw [← hcard]
  exact cardMask_le hI0 b D

theorem class_representatives_card_le_profiles (hI0 : ModelsISigma 0 M ∅)
    (s L J : M) {E : M → M → Prop} {A : M}
    (hA : IsClassRepresentatives s E A)
    (hE : ∀ x < s, ∀ y < s, E x y ↔
      ∀ j < L, bitM J j = 1 → bitM j x = bitM j y) :
    cardMask s A ≤ exp2 (cardMask L J) := by
  obtain ⟨f, hf, hb, hfs⟩ := exists_bitProfiles hI0 L J
  apply cardMask_le_of_delta0_injection hI0 s A (exp2 (cardMask L J)) f hf
    (fun x _ _ ↦ hb x)
  intro x hx hAx y hy hAy hxy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact ((hA.2 y hy).mp hAy x hlt
      ((hE x hx y hy).mpr ((hfs x y).mp hxy))).elim
  · exact heq
  · exact ((hA.2 x hx).mp hAx y hgt
      ((hE y hy x hx).mpr ((hfs y x).mp hxy.symm))).elim

end Pigeonhole_Principle.SourcePartition
