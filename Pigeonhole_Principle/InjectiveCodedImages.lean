module

public import Pigeonhole_Principle.UnitWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem coded_injective_length_le_cardMask (hI0 : ModelsISigma 0 M ∅)
    (b A K c n : M)
    (hbound : ∀ i < n, seqAt K c i < b)
    (hmem : ∀ i < n, bitM A (seqAt K c i) = 1)
    (hinj : ∀ i < n, ∀ j < n, seqAt K c i = seqAt K c j → i = j) :
    n ≤ cardMask b A := by
  by_contra hn
  have hshort : cardMask b A + 1 ≤ n := add_one_le_iff.mpr (not_le.mp hn)
  let φ : L2Formula 6 0 :=
    .bdExLt (.var 0)
      (.and (seqAtEqFormula (.var 2) (.var 3) (.var 4) (.var 6))
        (cardMaskEqFormula (.var 6) (.var 1) (.var 5)))
  have hφ : φ.IsSigma0 :=
    .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_cardMaskEqFormula _ _ _))
  let v : Fin 4 → M := ![b, A, K, c]
  have hev : ∀ i q : M, φ.Holds (Fin.snoc (Fin.snoc v i) q) Fin.elim0 ↔
      ∃ x < b, seqAt K c i = x ∧ cardMask x A = q := by
    intro i q
    simp only [φ, L2Formula.holds_bdExLt, L2Formula.holds_and,
      holds_seqAtEqFormula_iff hI0, holds_cardMaskEqFormula_iff hI0, L2Term.eval_var]
    rfl
  have htotal : ∀ i < cardMask b A + 1, ∃ q < cardMask b A,
      φ.Holds (Fin.snoc (Fin.snoc v i) q) Fin.elim0 := by
    intro i hi
    have hin : i < n := lt_of_lt_of_le hi hshort
    exact ⟨cardMask (seqAt K c i) A,
      cardMask_lt_of_bit hI0 (hbound i hin) (hmem i hin),
      (hev i _).mpr ⟨seqAt K c i, hbound i hin, rfl, rfl⟩⟩
  obtain ⟨i, j, q, hij, hj, _, hiq, hjq⟩ :=
    pigeonhole_sigma0_of_isigma0 hI0 φ hφ v Fin.elim0
      (fun j ↦ j.elim0) (cardMask b A) htotal
  obtain ⟨x, _, hix, hxq⟩ := (hev i q).mp hiq
  obtain ⟨y, _, hjy, hyq⟩ := (hev j q).mp hjq
  have hjn : j < n := lt_of_lt_of_le hj hshort
  have hin : i < n := lt_trans hij hjn
  have hAx : bitM A x = 1 := hix ▸ hmem i hin
  have hAy : bitM A y = 1 := hjy ▸ hmem j hjn
  have hxy : x = y := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have h := cardMask_lt_of_bit hI0 hlt hAx
      rw [hxq, hyq] at h
      exact (lt_irrefl q h).elim
    · exact heq
    · have h := cardMask_lt_of_bit hI0 hgt hAy
      rw [hxq, hyq] at h
      exact (lt_irrefl q h).elim
  exact (ne_of_lt hij) (hinj i hin j hjn (hix.trans (hxy.trans hjy.symm)))

theorem cardMask_injective_coded_image (hI0 : ModelsISigma 0 M ∅)
    (b A K c n : M)
    (hbound : ∀ i < n, seqAt K c i < b)
    (hinj : ∀ i < n, ∀ j < n, seqAt K c i = seqAt K c j → i = j)
    (himage : ∀ x < b, bitM A x = 1 ↔ ∃ i < n, seqAt K c i = x) :
    cardMask b A = n := by
  apply le_antisymm
  · exact cardMask_le_coded_length hI0 b A K c n
      (fun x hx hbit ↦ (himage x hx).mp hbit)
  · exact coded_injective_length_le_cardMask hI0 b A K c n hbound
      (fun i hi ↦ (himage _ (hbound i hi)).mpr ⟨i, hi, rfl⟩) hinj

theorem cardMask_definable_injective_image (hI0 : ModelsISigma 0 M ∅)
    (a A b D : M) (f : M → M)
    (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hbound : ∀ x < a, bitM A x = 1 → f x < b)
    (hinj : ∀ x < a, bitM A x = 1 →
      ∀ y < a, bitM A y = 1 → f x = f y → x = y)
    (himage : ∀ z < b, bitM D z = 1 ↔
      ∃ x < a, bitM A x = 1 ∧ f x = z) :
    cardMask b D = cardMask a A := by
  obtain ⟨c, _hc, hcs, hcinc⟩ := exists_coded_enumeration hI0 a A (cardMask a A) le_rfl
  have hcover := coded_enumeration_covers hI0 a A c hcs
  have hcomp : Delta0Function (fun v : Fin 1 → M ↦ f (seqAt a c (v 0))) :=
    hf.comp ![(fun v : Fin 1 → M ↦ seqAt a c (v 0))]
      (by intro i; fin_cases i; exact Delta0Function.seq hI0 (.const a) (.const c) (.var 0))
  obtain ⟨q, _hq, hqs⟩ := hcomp.exists_seq_code hI0 b (cardMask a A) (fun i hi ↦
    lt_trans (hbound _ (hcs i hi).1 (hcs i hi).2.1) (lt_exp2 b))
  simp only [Matrix.cons_val_zero] at hqs
  apply cardMask_injective_coded_image hI0 b D b q (cardMask a A)
  · intro i hi
    rw [hqs i hi]
    exact hbound _ (hcs i hi).1 (hcs i hi).2.1
  · intro i hi j hj heq
    rw [hqs i hi, hqs j hj] at heq
    have hs := hinj _ (hcs i hi).1 (hcs i hi).2.1
      _ (hcs j hj).1 (hcs j hj).2.1 heq
    rcases lt_trichotomy i j with hlt | hij | hgt
    · exact (ne_of_lt (hcinc i j hlt hj) hs).elim
    · exact hij
    · exact (ne_of_lt (hcinc j i hgt hi) hs.symm).elim
  · intro z hz
    rw [himage z hz]
    constructor
    · rintro ⟨x, hx, hAx, hfx⟩
      obtain ⟨i, hi, hix⟩ := hcover x hx hAx
      exact ⟨i, hi, by rw [hqs i hi, hix, hfx]⟩
    · rintro ⟨i, hi, hiz⟩
      refine ⟨seqAt a c i, (hcs i hi).1, (hcs i hi).2.1, ?_⟩
      rwa [hqs i hi] at hiz

end Pigeonhole_Principle
