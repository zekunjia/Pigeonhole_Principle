module

public import Pigeonhole_Principle.UniformBoundedMasks
public import Pigeonhole_Principle.BalancedSubsetCodes
public import Pigeonhole_Principle.BitmaskFunction

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

noncomputable def binomialFamilyFunction : UniformBoundedFunction.{u} 2 :=
  (UniformBoundedPredicate.exists_mask
    (UniformBoundedPredicate.eq (.card (.var 0) (.var 2)) (.var 1))
    (UniformBoundedFunction.exp2 (.var 0))).choose

theorem binomialFamilyFunction_spec {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (n k : M) :
    binomialFamilyFunction.{u}.eval ![n, k] < exp2 (exp2 n) ∧
      ∀ x < exp2 n, bitM (binomialFamilyFunction.{u}.eval ![n, k]) x = 1 ↔
        cardMask n x = k := by
  have h := (UniformBoundedPredicate.exists_mask
    (UniformBoundedPredicate.eq (.card (.var 0) (.var 2)) (.var 1))
    (UniformBoundedFunction.exp2 (.var 0))).choose_spec hI0 ![n, k]
  exact h

noncomputable def binomialFunction : UniformBoundedFunction.{u} 2 :=
  .card (.exp2 (.var 0)) binomialFamilyFunction

variable {M : Type u} [ExpArith M]

noncomputable def binomialM (n k : M) : M := binomialFunction.{u}.eval ![n, k]

theorem binomialM_eq (n k : M) :
    binomialM n k = cardMask (exp2 n) (binomialFamilyFunction.{u}.eval ![n, k]) := by
  simp only [binomialM, binomialFunction, UniformBoundedFunction.eval_card,
    UniformBoundedFunction.eval_exp2, UniformBoundedFunction.eval_var,
    Matrix.cons_val_zero]

theorem binomialM_delta0 (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ binomialM (v 0) (v 1)) := by
  apply (binomialFunction.{u}.delta0 hI0).congr
  intro v
  have he : ![v 0, v 1] = v := by ext j; fin_cases j <;> rfl
  exact (congrArg binomialFunction.eval he).symm

theorem Delta0Function.binomialM {r : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {f g : (Fin r → M) → M} (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ Pigeonhole_Principle.binomialM (f v) (g v)) :=
  (binomialM_delta0 hI0).comp ![f, g] (by intro j; fin_cases j <;> assumption)

theorem bitM_at_upper_bound_eq_zero {n x : M} (hx : x < exp2 n) :
    bitM x n = 0 := by
  have hd := divM_eq_and_modM_eq (a := x) (b := exp2 n) (q := 0) (r := x)
    (by simp) hx
  have hz := divM_eq_and_modM_eq (a := (0 : M)) (b := 2) (q := 0) (r := 0)
    (by simp) ExpArith.two_pos
  rw [bitM_def, hd.1, hz.2]

theorem cardMask_succ_of_lt (hI0 : ModelsISigma 0 M ∅) {n x : M}
    (hx : x < exp2 n) : cardMask (n + 1) x = cardMask n x := by
  rw [cardMask_succ hI0, bitM_at_upper_bound_eq_zero hx, add_zero]

theorem cardMask_add_top_bit (hI0 : ModelsISigma 0 M ∅) {n x : M}
    (hx : x < exp2 n) :
    x + exp2 n < exp2 (n + 1) ∧
      cardMask (n + 1) (x + exp2 n) = cardMask n x + 1 := by
  have h := insert_bit hI0 (n + 1) x n
    (lt_trans hx (exp2_strictMono (ExpArith.lt_add_one n)))
    (ExpArith.lt_add_one n) (bitM_at_upper_bound_eq_zero hx)
  exact ⟨h.1, h.2.1.trans (by rw [cardMask_succ_of_lt hI0 hx])⟩

theorem cardMask_eq_one_of_single_member (hI0 : ModelsISigma 0 M ∅)
    (B A s : M) (hs : s < B)
    (hbits : ∀ x < B, bitM A x = 1 ↔ x = s) : cardMask B A = 1 := by
  have hi := insert_bit hI0 B 0 s (exp2_pos _) hs (bitM_zero s)
  have hc : cardMask B A = cardMask B (0 + exp2 s) := by
    apply cardMask_congr hI0
    intro x hx
    have he : bitM A x = 1 ↔ bitM (0 + exp2 s) x = 1 := by
      rw [hbits x hx, hi.2.2 x]
      simp only [bitM_zero, zero_ne_one, or_false]
    rcases bitM_eq_zero_or_one hI0 A x with h | h
    · rcases bitM_eq_zero_or_one hI0 (0 + exp2 s) x with g | g
      · exact h.trans g.symm
      · exact (zero_ne_one (h.symm.trans (he.mpr g))).elim
    · exact h.trans (he.mp h).symm
  rw [hc, hi.2.1, cardMask_zero hI0, zero_add]

theorem cardMask_eq_zero_iff_of_lt (hI0 : ModelsISigma 0 M ∅)
    {n x : M} (hx : x < exp2 n) : cardMask n x = 0 ↔ x = 0 := by
  constructor
  · intro hc
    apply bitmask_ext hI0 hx (exp2_pos _)
    intro i hi
    rw [bitM_zero]
    rcases bitM_eq_zero_or_one hI0 x i with h | h
    · exact h
    · have ht := cardMask_lt_of_bit hI0 hi h
      rw [hc] at ht
      exact (not_lt_of_ge zero_le ht).elim
  · rintro rfl
    exact cardMask_zero hI0 n

theorem binomialM_zero_right (hI0 : ModelsISigma 0 M ∅) (n : M) :
    binomialM n 0 = 1 := by
  rw [binomialM_eq]
  apply cardMask_eq_one_of_single_member hI0 _ _ 0 (exp2_pos _)
  intro x hx
  exact ((binomialFamilyFunction_spec hI0 n 0).2 x hx).trans
    (cardMask_eq_zero_iff_of_lt hI0 hx)

theorem binomialM_self (hI0 : ModelsISigma 0 M ∅) (n : M) :
    binomialM n n = 1 := by
  obtain ⟨F, hF, hFc, hFs⟩ := exists_full_mask hI0 n
  rw [binomialM_eq]
  apply cardMask_eq_one_of_single_member hI0 _ _ F hF
  intro x hx
  rw [(binomialFamilyFunction_spec hI0 n n).2 x hx]
  constructor
  · intro hc
    apply bitmask_ext hI0 hx hF
    intro i hi
    rw [hFs i hi]
    rcases bitM_eq_zero_or_one hI0 x i with h | h
    · have hj := (insert_bit hI0 n x i hx hi h).2.1
      have hb := cardMask_le hI0 n (x + exp2 i)
      rw [hj, hc] at hb
      exact (not_le_of_gt (ExpArith.lt_add_one n) hb).elim
    · exact h
  · rintro rfl
    exact hFc

theorem binomialM_pos (hI0 : ModelsISigma 0 M ∅) {n k : M} (hk : k ≤ n) :
    0 < binomialM n k := by
  obtain ⟨F, _hF, hFc, _hFs⟩ := exists_full_mask hI0 n
  obtain ⟨x, hx, hxc, _hxs⟩ := BalancedSubset.exists_submask_card hI0 n F k
    (by simpa only [hFc] using hk)
  have hm := ((binomialFamilyFunction_spec hI0 n k).2 x hx).mpr hxc
  rw [binomialM_eq]
  exact lt_of_le_of_lt zero_le (cardMask_lt_of_bit hI0 hx hm)

theorem binomialM_eq_zero_of_lt (hI0 : ModelsISigma 0 M ∅) {n k : M}
    (hk : n < k) : binomialM n k = 0 := by
  apply le_antisymm _ zero_le
  by_contra hn
  have hpos : 0 < cardMask (exp2 n) (binomialFamilyFunction.eval ![n, k]) := by
    simpa only [binomialM_eq] using not_le.mp hn
  obtain ⟨x, hx, hxb, _hxc⟩ := exists_bit_at_rank hI0 _ _ 0 hpos
  have hxc := ((binomialFamilyFunction_spec hI0 n k).2 x hx).mp hxb
  exact not_le_of_gt hk (by simpa only [hxc] using cardMask_le hI0 n x)

theorem binomialM_succ_succ (hI0 : ModelsISigma 0 M ∅) (n k : M) :
    binomialM (n + 1) (k + 1) = binomialM n (k + 1) + binomialM n k := by
  let q := exp2 n
  let B := exp2 (n + 1)
  let A := binomialFamilyFunction.{u}.eval ![n + 1, k + 1]
  have hlow : Delta0Definable (fun w : Fin 1 → M ↦
      w 0 < q ∧ cardMask n (w 0) = k + 1) :=
    ((Delta0Function.var 0).lt (.const q)).and
      ((Delta0Function.card hI0 (.const n) (.var 0)).eq (.const (k + 1)))
  have hhigh : Delta0Definable (fun w : Fin 1 → M ↦
      ∃ y < q, cardMask n y = k ∧ y + q = w 0) := by
    have hp : Delta0Definable (fun w : Fin 2 → M ↦
        cardMask n (w 1) = k ∧ w 1 + q = w 0) :=
      ((Delta0Function.card hI0 (.const n) (.var 1)).eq (.const k)).and
        (((Delta0Function.var 1).add (.const q)).eq (.var 0))
    exact (hp.bounded_ex (.const q)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨D, _hD, hDs⟩ := hlow.exists_bitmask hI0 B
  obtain ⟨E, _hE, hEs⟩ := hhigh.exists_bitmask hI0 B
  simp only [Matrix.cons_val_zero] at hDs hEs
  have hDc : cardMask B D = binomialM n (k + 1) := by
    rw [binomialM_eq]
    apply cardMask_definable_injective_image hI0 q
      (binomialFamilyFunction.{u}.eval ![n, k + 1]) B D (fun x ↦ x) (.var 0)
    · intro x hx _hbit
      exact lt_trans hx (exp2_strictMono (ExpArith.lt_add_one n))
    · intro x _hx _hxb y _hy _hyb he
      exact he
    · intro z hz
      rw [hDs z hz]
      constructor
      · rintro ⟨hzq, hzc⟩
        exact ⟨z, hzq, ((binomialFamilyFunction_spec hI0 n (k + 1)).2 z hzq).mpr hzc,
          rfl⟩
      · rintro ⟨x, hx, hxb, rfl⟩
        exact ⟨hx, ((binomialFamilyFunction_spec hI0 n (k + 1)).2 x hx).mp hxb⟩
  have hEc : cardMask B E = binomialM n k := by
    rw [binomialM_eq]
    apply cardMask_definable_injective_image hI0 q
      (binomialFamilyFunction.{u}.eval ![n, k]) B E (fun x ↦ x + q)
      ((Delta0Function.var 0).add (.const q))
    · intro x hx _hbit
      exact (cardMask_add_top_bit hI0 hx).1
    · intro x _hx _hxb y _hy _hyb he
      exact add_right_cancel he
    · intro z hz
      rw [hEs z hz]
      constructor
      · rintro ⟨x, hx, hxc, he⟩
        exact ⟨x, hx, ((binomialFamilyFunction_spec hI0 n k).2 x hx).mpr hxc, he⟩
      · rintro ⟨x, hx, hxb, he⟩
        exact ⟨x, hx, ((binomialFamilyFunction_spec hI0 n k).2 x hx).mp hxb, he⟩
  have hpartition : cardMask B D + cardMask B E = cardMask B A := by
    apply cardMask_partition hI0
    intro x hx
    have hexc : ¬ (bitM D x = 1 ∧ bitM E x = 1) := by
      rintro ⟨hd, he⟩
      have hdq := ((hDs x hx).mp hd).1
      obtain ⟨y, _hy, _hyc, hyx⟩ := (hEs x hx).mp he
      have hqx : q ≤ x := by rw [← hyx]; exact le_add_of_nonneg_left zero_le
      exact not_lt_of_ge hqx hdq
    have hiff : bitM A x = 1 ↔ bitM D x = 1 ∨ bitM E x = 1 := by
      rw [(binomialFamilyFunction_spec hI0 (n + 1) (k + 1)).2 x hx,
        hDs x hx, hEs x hx]
      by_cases hxq : x < q
      · have hn : ¬ ∃ y < q, cardMask n y = k ∧ y + q = x := by
          rintro ⟨y, _hy, _hc, hyx⟩
          have hqx : q ≤ x := by rw [← hyx]; exact le_add_of_nonneg_left zero_le
          exact not_lt_of_ge hqx hxq
        rw [cardMask_succ_of_lt hI0 hxq]
        simp only [hxq, true_and, hn, or_false]
      · obtain ⟨r, hxr⟩ := exists_add_of_le (not_lt.mp hxq)
        have hr : r < q := by
          apply (add_lt_add_iff_left q).mp
          simpa only [B, exp2_succ, hxr] using hx
        have hxr' : r + q = x := by simpa only [add_comm] using hxr.symm
        rw [← hxr', (cardMask_add_top_bit hI0 hr).2]
        have hn : ¬ r + q < q := not_lt_of_ge (le_add_of_nonneg_left zero_le)
        simp only [hn, false_and, false_or, add_left_inj]
        constructor
        · intro hc
          exact ⟨r, hr, hc, rfl⟩
        · rintro ⟨y, _hy, hyc, he⟩
          exact he ▸ hyc
    rcases bitM_eq_zero_or_one hI0 A x with ha | ha <;>
      rcases bitM_eq_zero_or_one hI0 D x with hd | hd <;>
      rcases bitM_eq_zero_or_one hI0 E x with he | he <;>
      simp only [ha, hd, he, zero_ne_one, eq_self, or_true, or_false,
        and_true, and_false, not_false_eq_true,
        not_true_eq_false, iff_true, iff_false, zero_add, add_zero]
        at hexc hiff ⊢
  rw [hDc, hEc] at hpartition
  exact hpartition.symm

end Pigeonhole_Principle
