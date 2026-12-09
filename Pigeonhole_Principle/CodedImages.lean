module

public import Pigeonhole_Principle.InternalPigeonhole

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem coded_length_le_cardMask (hI0 : ModelsISigma 0 M S) (b A K c n : M)
    (hbound : ∀ i < n, seqAt K c i < b)
    (hmem : ∀ i < n, bitM A (seqAt K c i) = 1)
    (hinc : ∀ i j : M, i < j → j < n → seqAt K c i < seqAt K c j) :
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
  have hxy : x < y := by rw [← hix, ← hjy]; exact hinc i j hij hjn
  have hbit : bitM A x = 1 := hix ▸ hmem i hin
  have hlt := cardMask_lt_of_bit hI0 hxy hbit
  rw [hxq, hyq] at hlt
  exact lt_irrefl q hlt

theorem cardMask_le_coded_length (hI0 : ModelsISigma 0 M S) (b A K c n : M)
    (hcover : ∀ x < b, bitM A x = 1 → ∃ i < n, seqAt K c i = x) :
    cardMask b A ≤ n := by
  by_contra hn
  have hlarge : n + 1 ≤ cardMask b A := add_one_le_iff.mpr (not_le.mp hn)
  obtain ⟨d, _, hd, hinc⟩ := exists_coded_enumeration hI0 b A (n + 1) hlarge
  let φ : L2Formula 6 0 :=
    .bdExLt (.var 0)
      (.and (seqAtEqFormula (.var 0) (.var 1) (.var 4) (.var 6))
        (seqAtEqFormula (.var 2) (.var 3) (.var 5) (.var 6)))
  have hφ : φ.IsSigma0 :=
    .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))
  let v : Fin 4 → M := ![b, d, K, c]
  have hev : ∀ i j : M, φ.Holds (Fin.snoc (Fin.snoc v i) j) Fin.elim0 ↔
      ∃ x < b, seqAt b d i = x ∧ seqAt K c j = x := by
    intro i j
    simp only [φ, L2Formula.holds_bdExLt, L2Formula.holds_and,
      holds_seqAtEqFormula_iff hI0, L2Term.eval_var]
    rfl
  have htotal : ∀ i < n + 1, ∃ j < n,
      φ.Holds (Fin.snoc (Fin.snoc v i) j) Fin.elim0 := by
    intro i hi
    obtain ⟨hbound, hbit, _⟩ := hd i hi
    obtain ⟨j, hj, heq⟩ := hcover _ hbound hbit
    exact ⟨j, hj, (hev i j).mpr ⟨seqAt b d i, hbound, rfl, heq⟩⟩
  obtain ⟨i, j, q, hij, hj, _, hiq, hjq⟩ :=
    pigeonhole_sigma0_of_isigma0 hI0 φ hφ v Fin.elim0
      (fun j ↦ j.elim0) n htotal
  obtain ⟨x, _, hix, hqx⟩ := (hev i q).mp hiq
  obtain ⟨y, _, hjy, hqy⟩ := (hev j q).mp hjq
  have heq : seqAt b d i = seqAt b d j :=
    hix.trans (hqx.symm.trans (hqy.trans hjy.symm))
  exact (ne_of_lt (hinc i j hij hj)) heq

theorem cardMask_coded_image (hI0 : ModelsISigma 0 M S) (b A K c n : M)
    (hbound : ∀ i < n, seqAt K c i < b)
    (hinc : ∀ i j : M, i < j → j < n → seqAt K c i < seqAt K c j)
    (himage : ∀ x < b, bitM A x = 1 ↔ ∃ i < n, seqAt K c i = x) :
    cardMask b A = n := by
  apply le_antisymm
  · exact cardMask_le_coded_length hI0 b A K c n
      (fun x hx hbit ↦ (himage x hx).mp hbit)
  · exact coded_length_le_cardMask hI0 b A K c n hbound
      (fun i hi ↦ (himage _ (hbound i hi)).mpr ⟨i, hi, rfl⟩) hinc

end Pigeonhole_Principle
