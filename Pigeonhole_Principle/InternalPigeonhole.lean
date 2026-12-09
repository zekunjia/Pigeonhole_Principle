module

public import Pigeonhole_Principle.InternalCardinality
public import Pigeonhole_Principle.BoundedComprehension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem exists_color_fiber (hI0 : ModelsISigma 0 M S) (K c N i : M) :
    ∃ A < exp2 N, ∀ x < N, bitM A x = 1 ↔ seqAt K c x = i := by
  let φ : L2Formula 4 0 := seqAtEqFormula (.var 0) (.var 1) (.var 3) (.var 2)
  let v : Fin 3 → M := ![K, c, i]
  obtain ⟨A, hA, hbit⟩ := exists_bitmask_of_sigma0 hI0 φ
    (isSigma0_seqAtEqFormula _ _ _ _) v Fin.elim0 (fun j ↦ j.elim0) N
  refine ⟨A, hA, fun x hx ↦ (hbit x hx).trans ?_⟩
  rw [holds_seqAtEqFormula_iff hI0]
  rfl

theorem bitM_eq_of_one_iff (hI0 : ModelsISigma 0 M S) (A B x : M)
    (h : bitM A x = 1 ↔ bitM B x = 1) : bitM A x = bitM B x := by
  rcases bitM_eq_zero_or_one hI0 A x with ha | ha
  · rcases bitM_eq_zero_or_one hI0 B x with hb | hb
    · rw [ha, hb]
    · have ha' := h.mpr hb
      exact (zero_ne_one (ha.symm.trans ha')).elim
  · rw [ha, h.mp ha]

theorem exists_large_color_fiber (hI0 : ModelsISigma 0 M S) (K c k a : M)
    (hcolor : ∀ x < k * a + 1, seqAt K c x < k) :
    ∃ i < k, ∃ A < exp2 (k * a + 1),
      (∀ x < k * a + 1, bitM A x = 1 ↔ seqAt K c x = i) ∧
      a + 1 ≤ cardMask (k * a + 1) A := by
  by_contra hno
  have hsmall : ∀ i < k, ∀ A < exp2 (k * a + 1),
      (∀ x < k * a + 1, bitM A x = 1 ↔ seqAt K c x = i) →
      cardMask (k * a + 1) A ≤ a := by
    intro i hi A hA hF
    by_contra hn
    exact hno ⟨i, hi, A, hA, hF, add_one_le_iff.mpr (not_le.mp hn)⟩
  let φ : L2Formula 6 0 :=
    .bdExLt (.var 2)
      (.bdExLt (.exp2 (.add (.mul (.var 2) (.var 3)) .one))
        (.bdExLt (.var 3)
          (.and (seqAtEqFormula (.var 0) (.var 1) (.var 4) (.var 6))
            (.and
              (.bdAllLt (.add (.mul (.var 2) (.var 3)) .one)
                ((bitMEqFormula (.var 7) (.var 9) .one).iff
                  (seqAtEqFormula (.var 0) (.var 1) (.var 9) (.var 6))))
              (.and (cardMaskEqFormula (.var 4) (.var 7) (.var 8))
                (.eq (.var 5) (.add (.mul (.var 3) (.var 6)) (.var 8))))))))
  have hφ : φ.IsSigma0 :=
    .bdExLt _ (.bdExLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (.and (.bdAllLt _ ((isSigma0_bitMEqFormula _ _ _).iff
        (isSigma0_seqAtEqFormula _ _ _ _)))
        (.and (isSigma0_cardMaskEqFormula _ _ _) (.eq _ _))))))
  let v : Fin 4 → M := ![K, c, k, a]
  have hev : ∀ x z : M, φ.Holds (Fin.snoc (Fin.snoc v x) z) Fin.elim0 ↔
      ∃ i < k, ∃ A < exp2 (k * a + 1), ∃ q < a,
        seqAt K c x = i ∧
        (∀ t < k * a + 1, bitM A t = 1 ↔ seqAt K c t = i) ∧
        cardMask x A = q ∧ z = a * i + q := by
    intro x z
    simp only [φ, L2Formula.holds_bdExLt, L2Formula.holds_bdAllLt,
      L2Formula.holds_and, L2Formula.holds_iff, L2Formula.holds_eq,
      holds_seqAtEqFormula_iff hI0, holds_bitMEqFormula_iff hI0,
      holds_cardMaskEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2,
      L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one]
    rfl
  have htotal : ∀ x < k * a + 1, ∃ z < k * a,
      φ.Holds (Fin.snoc (Fin.snoc v x) z) Fin.elim0 := by
    intro x hx
    obtain ⟨A, hA, hF⟩ := exists_color_fiber hI0 K c (k * a + 1) (seqAt K c x)
    have hbit : bitM A x = 1 := (hF x hx).mpr rfl
    have hrank : cardMask x A < a :=
      lt_of_lt_of_le (cardMask_lt_of_bit hI0 hx hbit)
        (hsmall _ (hcolor x hx) A hA hF)
    have hz : a * seqAt K c x + cardMask x A < k * a := calc
      a * seqAt K c x + cardMask x A < a * seqAt K c x + a := add_lt_add_right hrank _
      _ = a * (seqAt K c x + 1) := by ring
      _ ≤ a * k := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr (hcolor x hx)) zero_le
      _ = k * a := mul_comm _ _
    refine ⟨_, hz, (hev x _).mpr ⟨seqAt K c x, hcolor x hx, A, hA,
      cardMask x A, hrank, rfl, hF, rfl, rfl⟩⟩
  obtain ⟨x, y, z, hxy, hy, _, hxz, hyz⟩ :=
    pigeonhole_sigma0_of_isigma0 hI0 φ hφ v Fin.elim0
      (fun j ↦ j.elim0) (k * a) htotal
  obtain ⟨i, _, A, _, q, hq, hxi, hFA, hqx, hzq⟩ := (hev x z).mp hxz
  obtain ⟨j, _, B, _, r, hr, hyj, hFB, hry, hzr⟩ := (hev y z).mp hyz
  obtain ⟨hij, hqr⟩ := div_mod_unique hzq hq hzr hr
  rw [← hij] at hFB
  have hbit : bitM A x = 1 := (hFA x (lt_trans hxy hy)).mpr hxi
  have hrank : cardMask x A < cardMask y A := cardMask_lt_of_bit hI0 hxy hbit
  have hsame : cardMask y A = cardMask y B :=
    cardMask_congr hI0 y A B (fun t ht ↦ bitM_eq_of_one_iff hI0 A B t
      ((hFA t (lt_trans ht hy)).trans (hFB t (lt_trans ht hy)).symm))
  rw [hqx, hsame, hry, hqr] at hrank
  exact lt_irrefl r hrank

theorem coded_ramsey_singletons (hI0 : ModelsISigma 0 M S) (K c k a : M)
    (hcolor : ∀ x < k * a + 1, seqAt K c x < k) :
    ∃ i < k, ∃ code < exp2 ((k * a + 1) * (a + 1)),
      (∀ x < a + 1, seqAt (k * a + 1) code x < k * a + 1 ∧
        seqAt K c (seqAt (k * a + 1) code x) = i) ∧
      (∀ x y : M, x < y → y < a + 1 →
        seqAt (k * a + 1) code x < seqAt (k * a + 1) code y) := by
  obtain ⟨i, hi, A, _, hF, hcard⟩ := exists_large_color_fiber hI0 K c k a hcolor
  obtain ⟨code, hc, hseq, hinc⟩ := exists_coded_enumeration hI0 (k * a + 1) A (a + 1) hcard
  refine ⟨i, hi, code, hc, fun x hx ↦ ?_, hinc⟩
  obtain ⟨hbound, hbit, _⟩ := hseq x hx
  exact ⟨hbound, (hF _ hbound).mp hbit⟩

end Pigeonhole_Principle
