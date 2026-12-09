module

public import Pigeonhole_Principle.InternalSums
public import Pigeonhole_Principle.CodedImageMasks
public import Pigeonhole_Principle.UnitWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem CodedWeight.exists_constant (hI0 : ModelsISigma 0 M ∅) (B A q : M) :
    ∃ μ : CodedWeight B A, (∀ x < B, μ.value x = q) ∧ μ.norm = q * cardMask B A := by
  obtain ⟨c, hc, hcs⟩ := (Delta0Function.const (n := 1) q).exists_seq_code hI0 (q + 1) B
    (fun _ _ ↦ lt_trans (ExpArith.lt_add_one q) (lt_exp2 _))
  let μ := CodedWeight.ofRow hI0 B A (q + 1) c hc
  have hμ : ∀ x < B, μ.value x = q := hcs
  obtain ⟨K, r, hr, hn⟩ := μ.exists_sum_trace hI0
  have hs : IsInternalSum B (fun x ↦ q * bitM A x) (seqAt K r) := by
    refine ⟨hr.2.1, fun x hx ↦ ?_⟩
    rw [hr.2.2 x hx, hμ x hx, mul_comm (bitM A x) q]
  have heq : seqAt K r B = q * cardMask B A :=
    IsInternalSum.congr hI0 (F := seqAt K r) (G := fun x ↦ q * cardMask x A)
      (.seq hI0 (.const K) (.const r) (.var 0))
      ((Delta0Function.const q).mul (.card hI0 (.var 0) (.const A)))
      hs ((IsInternalSum.card hI0 B A).mul_left q) (fun _ _ ↦ rfl) B le_rfl
  exact ⟨μ, hμ, hn.symm.trans heq⟩

theorem radix_two_injective (_hI0 : ModelsISigma 0 M ∅)
    {B x x' y y' : M} (hx : x < B) (hx' : x' < B)
    (he : x + B * y = x' + B * y') : x = x' ∧ y = y' := by
  have h1 := divM_eq_and_modM_eq (a := x + B * y) (b := B)
    (q := y) (r := x) (by ac_rfl) hx
  have h2 := divM_eq_and_modM_eq (a := x' + B * y') (b := B)
    (q := y') (r := x') (by ac_rfl) hx'
  exact ⟨h1.2.symm.trans ((congrArg (fun z ↦ modM z B) he).trans h2.2),
    h1.1.symm.trans ((congrArg (fun z ↦ divM z B) he).trans h2.1)⟩

theorem exists_radix_product_mask (hI0 : ModelsISigma 0 M ∅) (B A D C : M) :
    ∃ R < exp2 (B * D), cardMask (B * D) R = cardMask B A * cardMask D C ∧
      ∀ z < B * D, bitM R z = 1 ↔
        ∃ x < B, bitM A x = 1 ∧ ∃ y < D, bitM C y = 1 ∧ x + B * y = z := by
  obtain ⟨e, _he, hentry, hinc⟩ :=
    exists_coded_enumeration hI0 D C (cardMask D C) le_rfl
  have hcover := coded_enumeration_covers hI0 D C e hentry
  obtain ⟨μ, hμ, hnorm⟩ := CodedWeight.exists_constant hI0 B A (cardMask D C)
  let f : M → M := fun p ↦ mUnpair1 p + B * seqAt D e (mUnpair2 p)
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) :=
    (Delta0Function.unpairLeft hI0 (.var 0)).add
      ((Delta0Function.const B).mul
        (.seq hI0 (.const D) (.const e) (.unpairRight hI0 (.var 0))))
  have hmem (p : M) (hp : p < μ.copyBound) (hb : bitM μ.copies p = 1) :
      mUnpair1 p < B ∧ bitM A (mUnpair1 p) = 1 ∧ mUnpair2 p < cardMask D C := by
    obtain ⟨hx, hxA, hj⟩ := (μ.copies_spec p hp).mp hb
    change mUnpair2 p < μ.value (mUnpair1 p) at hj
    exact ⟨hx, hxA, by simpa only [hμ _ hx] using hj⟩
  have hfbound (p : M) (hp : p < μ.copyBound) (hb : bitM μ.copies p = 1) : f p < B * D := by
    obtain ⟨hx, _hA, hj⟩ := hmem p hp hb
    have hd := (hentry _ hj).1
    calc
      f p = B * seqAt D e (mUnpair2 p) + mUnpair1 p := add_comm _ _
      _ < B * seqAt D e (mUnpair2 p) + B := add_lt_add_right hx _
      _ = B * (seqAt D e (mUnpair2 p) + 1) := by ring
      _ ≤ B * D := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hd) zero_le
  have hfinj : ∀ p < μ.copyBound, bitM μ.copies p = 1 →
      ∀ p' < μ.copyBound, bitM μ.copies p' = 1 → f p = f p' → p = p' := by
    intro p hp hb p' hp' hb' he
    obtain ⟨hx, _hA, hj⟩ := hmem p hp hb
    obtain ⟨hx', _hA', hj'⟩ := hmem p' hp' hb'
    obtain ⟨hxx, hee⟩ := radix_two_injective hI0 hx hx' he
    have hjj : mUnpair2 p = mUnpair2 p' := by
      rcases lt_trichotomy (mUnpair2 p) (mUnpair2 p') with hlt | hEq | hgt
      · exact (ne_of_lt (hinc _ _ hlt hj') hee).elim
      · exact hEq
      · exact (ne_of_lt (hinc _ _ hgt hj) hee.symm).elim
    rw [← mPair_mUnpair hI0 p, ← mPair_mUnpair hI0 p', hxx, hjj]
  obtain ⟨R, hR, hRc, hRbits⟩ := exists_injective_image_mask hI0 μ.copyBound μ.copies
    (B * D) f hf hfbound hfinj
  refine ⟨R, hR, ?_, fun z hz ↦ ?_⟩
  · exact hRc.trans (hnorm.trans (mul_comm _ _))
  · rw [hRbits z hz]
    constructor
    · rintro ⟨p, hp, hb, he⟩
      obtain ⟨hx, hA, hj⟩ := hmem p hp hb
      exact ⟨mUnpair1 p, hx, hA, seqAt D e (mUnpair2 p),
        (hentry _ hj).1, (hentry _ hj).2.1, he⟩
    · rintro ⟨x, hx, hA, y, hy, hC, he⟩
      obtain ⟨j, hj, hje⟩ := hcover y hy hC
      have hq : j < μ.value x := by rw [hμ x hx]; exact hj
      have hm := μ.pair_mem hI0 hx hA hq
      refine ⟨mPair x j, hm.1, hm.2, ?_⟩
      simpa only [f, mUnpair1_mPair hI0, mUnpair2_mPair hI0, hje] using he

end Pigeonhole_Principle
