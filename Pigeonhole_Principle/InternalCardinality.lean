module

public import PaperLib.Logic.ReverseMathematics.WeakArithmeticPrinciples
import Mathlib.Tactic.Ring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem coded_trace_eq (hI0 : ModelsISigma 0 M S) (a K c L d : M)
    (hzero : seqAt K c 0 = seqAt L d 0)
    (hstep : ∀ i < a, seqAt K c i = seqAt L d i →
      seqAt K c (i + 1) = seqAt L d (i + 1)) :
    ∀ i ≤ a, seqAt K c i = seqAt L d i := by
  let φ : L2Formula 6 0 :=
    .imp (.le (.var 5) (.var 0))
      (.bdExLt (.exp2 (.var 1))
        (.and (seqAtEqFormula (.var 1) (.var 2) (.var 5) (.var 6))
          (seqAtEqFormula (.var 3) (.var 4) (.var 5) (.var 6))))
  have hφ : φ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _)
      (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
        (isSigma0_seqAtEqFormula _ _ _ _)))
  let v : Fin 5 → M := ![a, K, c, L, d]
  have hev : ∀ i : M, φ.Holds (Fin.snoc v i) Fin.elim0 ↔
      (i ≤ a → seqAt K c i = seqAt L d i) := by
    intro i
    simp only [φ, L2Formula.holds_imp, L2Formula.holds_le,
      L2Formula.holds_bdExLt, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0,
      L2Term.eval_var, L2Term.eval_exp2]
    change (i ≤ a → ∃ z < exp2 K, seqAt K c i = z ∧ seqAt L d i = z) ↔
      (i ≤ a → seqAt K c i = seqAt L d i)
    exact ⟨fun h hi ↦ by obtain ⟨z, _, h₁, h₂⟩ := h hi; exact h₁.trans h₂.symm,
      fun h hi ↦ ⟨seqAt K c i, seqAt_lt hI0 _ _ _, rfl, (h hi).symm⟩⟩
  have hz : φ.Holds (Fin.snoc v 0) Fin.elim0 := (hev 0).mpr fun _ ↦ hzero
  have hs : ∀ i : M, φ.Holds (Fin.snoc v i) Fin.elim0 →
      φ.Holds (Fin.snoc v (i + 1)) Fin.elim0 := by
    intro i hi
    apply (hev _).mpr
    intro hia
    have hlt : i < a := add_one_le_iff.mp hia
    exact hstep i hlt ((hev i).mp hi (le_of_lt hlt))
  exact fun i hi ↦ (hev i).mp
    (hI0 φ hφ v Fin.elim0 (fun j ↦ Fin.elim0 j) hz hs i) hi

theorem coded_trace_le (hI0 : ModelsISigma 0 M S) (a K c L d : M)
    (hzero : seqAt K c 0 ≤ seqAt L d 0)
    (hstep : ∀ i < a, seqAt K c i ≤ seqAt L d i →
      seqAt K c (i + 1) ≤ seqAt L d (i + 1)) :
    ∀ i ≤ a, seqAt K c i ≤ seqAt L d i := by
  let φ : L2Formula 6 0 :=
    .imp (.le (.var 5) (.var 0))
      (.bdExLt (.exp2 (.var 1))
        (.bdExLt (.exp2 (.var 3))
          (.and (seqAtEqFormula (.var 1) (.var 2) (.var 5) (.var 6))
            (.and (seqAtEqFormula (.var 3) (.var 4) (.var 5) (.var 7))
              (.le (.var 6) (.var 7))))))
  have hφ : φ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _)
      (.bdExLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
        (.and (isSigma0_seqAtEqFormula _ _ _ _) (.le _ _)))))
  let v : Fin 5 → M := ![a, K, c, L, d]
  have hev : ∀ i : M, φ.Holds (Fin.snoc v i) Fin.elim0 ↔
      (i ≤ a → seqAt K c i ≤ seqAt L d i) := by
    intro i
    simp only [φ, L2Formula.holds_imp, L2Formula.holds_le,
      L2Formula.holds_bdExLt, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0,
      L2Term.eval_var, L2Term.eval_exp2]
    change (i ≤ a → ∃ x < exp2 K, ∃ y < exp2 L,
      seqAt K c i = x ∧ seqAt L d i = y ∧ x ≤ y) ↔
      (i ≤ a → seqAt K c i ≤ seqAt L d i)
    constructor
    · intro h hi
      obtain ⟨x, _, y, _, hx, hy, hxy⟩ := h hi
      rwa [hx, hy]
    · intro h hi
      exact ⟨seqAt K c i, seqAt_lt hI0 _ _ _, seqAt L d i,
        seqAt_lt hI0 _ _ _, rfl, rfl, h hi⟩
  have hz : φ.Holds (Fin.snoc v 0) Fin.elim0 := (hev 0).mpr fun _ ↦ hzero
  have hs : ∀ i : M, φ.Holds (Fin.snoc v i) Fin.elim0 →
      φ.Holds (Fin.snoc v (i + 1)) Fin.elim0 := by
    intro i hi
    apply (hev _).mpr
    intro hia
    have hlt : i < a := add_one_le_iff.mp hia
    exact hstep i hlt ((hev i).mp hi (le_of_lt hlt))
  exact fun i hi ↦ (hev i).mp
    (hI0 φ hφ v Fin.elim0 (fun j ↦ Fin.elim0 j) hz hs i) hi

theorem coded_trace_mono (hI0 : ModelsISigma 0 M S) (a K c : M)
    (hstep : ∀ i < a, seqAt K c i ≤ seqAt K c (i + 1)) :
    ∀ i j : M, i ≤ j → j ≤ a → seqAt K c i ≤ seqAt K c j := by
  intro i
  let φ : L2Formula 5 0 :=
    .imp (.le (.var 4) (.var 0))
      (.imp (.le (.var 3) (.var 4))
        (.bdExLt (.exp2 (.var 1))
          (.bdExLt (.exp2 (.var 1))
            (.and (seqAtEqFormula (.var 1) (.var 2) (.var 3) (.var 5))
              (.and (seqAtEqFormula (.var 1) (.var 2) (.var 4) (.var 6))
                (.le (.var 5) (.var 6)))))))
  have hφ : φ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.imp (.le _ _)
      (.bdExLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
        (.and (isSigma0_seqAtEqFormula _ _ _ _) (.le _ _))))))
  let v : Fin 4 → M := ![a, K, c, i]
  have hev : ∀ j : M, φ.Holds (Fin.snoc v j) Fin.elim0 ↔
      (j ≤ a → i ≤ j → seqAt K c i ≤ seqAt K c j) := by
    intro j
    simp only [φ, L2Formula.holds_imp, L2Formula.holds_le,
      L2Formula.holds_bdExLt, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0,
      L2Term.eval_var, L2Term.eval_exp2]
    change (j ≤ a → i ≤ j → ∃ x < exp2 K, ∃ y < exp2 K,
      seqAt K c i = x ∧ seqAt K c j = y ∧ x ≤ y) ↔
      (j ≤ a → i ≤ j → seqAt K c i ≤ seqAt K c j)
    constructor
    · intro h hj hij
      obtain ⟨x, _, y, _, hx, hy, hxy⟩ := h hj hij
      rwa [hx, hy]
    · intro h hj hij
      exact ⟨seqAt K c i, seqAt_lt hI0 _ _ _, seqAt K c j,
        seqAt_lt hI0 _ _ _, rfl, rfl, h hj hij⟩
  have hz : φ.Holds (Fin.snoc v 0) Fin.elim0 := (hev 0).mpr fun _ hi ↦ by
    have h : i = 0 := le_antisymm hi zero_le
    rw [h]
  have hs : ∀ j : M, φ.Holds (Fin.snoc v j) Fin.elim0 →
      φ.Holds (Fin.snoc v (j + 1)) Fin.elim0 := by
    intro j hj
    apply (hev _).mpr
    intro hja hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · have hjlt : j < a := add_one_le_iff.mp hja
      exact le_trans ((hev j).mp hj (le_of_lt hjlt) (lt_add_one_iff.mp hlt))
        (hstep j hjlt)
    · rw [heq]
  intro j hij hja
  exact (hev j).mp (hI0 φ hφ v Fin.elim0 (fun j ↦ Fin.elim0 j) hz hs j) hja hij

theorem cardMask_eq_of_recurrence (hI0 : ModelsISigma 0 M S)
    (a A K c : M) (hzero : seqAt K c 0 = 0)
    (hstep : ∀ i < a, seqAt K c (i + 1) = seqAt K c i + bitM A i) :
    cardMask a A = seqAt K c a := by
  obtain ⟨d, hd, _⟩ := exists_cardMaskTrace hI0 a A
  rw [cardMask_eq_of_trace hI0 hd]
  apply coded_trace_eq hI0 a (a + 1) d K c _ _ a le_rfl
  · rw [hd.2.1, hzero]
  · intro i hi heq
    rw [hd.2.2 i hi, hstep i hi, heq]

theorem cardMask_succ (hI0 : ModelsISigma 0 M S) (a A : M) :
    cardMask (a + 1) A = cardMask a A + bitM A a := by
  obtain ⟨c, hc, _⟩ := exists_cardMaskTrace hI0 (a + 1) A
  have hpre : cardMask a A = seqAt (a + 1 + 1) c a :=
    cardMask_eq_of_recurrence hI0 a A (a + 1 + 1) c hc.2.1
      (fun i hi ↦ hc.2.2 i (lt_trans hi (ExpArith.lt_add_one a)))
  rw [cardMask_eq_of_trace hI0 hc, hc.2.2 a (ExpArith.lt_add_one a), hpre]

theorem cardMask_congr (hI0 : ModelsISigma 0 M S) (a A B : M)
    (hbits : ∀ i < a, bitM A i = bitM B i) : cardMask a A = cardMask a B := by
  obtain ⟨c, hc, _⟩ := exists_cardMaskTrace hI0 a A
  obtain ⟨d, hd, _⟩ := exists_cardMaskTrace hI0 a B
  rw [cardMask_eq_of_trace hI0 hc, cardMask_eq_of_trace hI0 hd]
  apply coded_trace_eq hI0 a (a + 1) c (a + 1) d _ _ a le_rfl
  · rw [hc.2.1, hd.2.1]
  · intro i hi heq
    rw [hc.2.2 i hi, hd.2.2 i hi, heq, hbits i hi]

theorem cardMask_le_of_bits_le (hI0 : ModelsISigma 0 M S) (a A B : M)
    (hbits : ∀ i < a, bitM A i ≤ bitM B i) : cardMask a A ≤ cardMask a B := by
  obtain ⟨c, hc, _⟩ := exists_cardMaskTrace hI0 a A
  obtain ⟨d, hd, _⟩ := exists_cardMaskTrace hI0 a B
  rw [cardMask_eq_of_trace hI0 hc, cardMask_eq_of_trace hI0 hd]
  apply coded_trace_le hI0 a (a + 1) c (a + 1) d _ _ a le_rfl
  · rw [hc.2.1, hd.2.1]
  · intro i hi heq
    rw [hc.2.2 i hi, hd.2.2 i hi]
    exact add_le_add heq (hbits i hi)

theorem cardMask_mono_endpoint (hI0 : ModelsISigma 0 M S) (A : M)
    {a b : M} (hab : a ≤ b) : cardMask a A ≤ cardMask b A := by
  obtain ⟨c, hc, _⟩ := exists_cardMaskTrace hI0 b A
  have ha : cardMask a A = seqAt (b + 1) c a :=
    cardMask_eq_of_recurrence hI0 a A (b + 1) c hc.2.1
      (fun i hi ↦ hc.2.2 i (lt_of_lt_of_le hi hab))
  rw [ha, cardMask_eq_of_trace hI0 hc]
  exact coded_trace_mono hI0 b (b + 1) c
    (fun i hi ↦ by rw [hc.2.2 i hi]; exact le_self_add) a b hab le_rfl

theorem cardMask_lt_of_bit (hI0 : ModelsISigma 0 M S) {A x y : M}
    (hxy : x < y) (hx : bitM A x = 1) : cardMask x A < cardMask y A := by
  have hmono := cardMask_mono_endpoint hI0 A (add_one_le_iff.mpr hxy)
  rw [cardMask_succ hI0, hx] at hmono
  exact lt_of_lt_of_le (ExpArith.lt_add_one _) hmono

theorem exists_bit_at_rank (hI0 : ModelsISigma 0 M S) (a A q : M)
    (hq : q < cardMask a A) :
    ∃ x < a, bitM A x = 1 ∧ cardMask x A = q := by
  let φ : L2Formula 4 0 :=
    .and (.lt (.var 3) (.var 0))
      (.bdExLe (.add (.var 3) .one)
        (.and (cardMaskEqFormula (.add (.var 3) .one) (.var 1) (.var 4))
          (.lt (.var 2) (.var 4))))
  have hφ : φ.IsSigma0 :=
    .and (.lt _ _) (.bdExLe _ (.and (isSigma0_cardMaskEqFormula _ _ _) (.lt _ _)))
  let v : Fin 3 → M := ![a, A, q]
  have hev : ∀ x : M, φ.Holds (Fin.snoc v x) Fin.elim0 ↔
      x < a ∧ q < cardMask (x + 1) A := by
    intro x
    simp only [φ, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_bdExLe,
      holds_cardMaskEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_add, L2Term.eval_one]
    change (x < a ∧ ∃ z ≤ x + 1, cardMask (x + 1) A = z ∧ q < z) ↔
      x < a ∧ q < cardMask (x + 1) A
    constructor
    · rintro ⟨hxa, z, _, hz, hqz⟩
      exact ⟨hxa, hz.symm ▸ hqz⟩
    · rintro ⟨hxa, hqz⟩
      exact ⟨hxa, cardMask (x + 1) A, cardMask_le hI0 _ _, rfl, hqz⟩
  have ha : 0 < a := lt_of_le_of_lt zero_le (lt_of_lt_of_le hq (cardMask_le hI0 a A))
  obtain ⟨d, hd⟩ := exists_add_of_le (show (1 : M) ≤ a by simpa using add_one_le_iff.mpr ha)
  have hda : a = d + 1 := by simpa [add_comm] using hd
  obtain ⟨x, hx, hmin⟩ := exists_least_sigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ Fin.elim0 j) ⟨d, (hev d).mpr ⟨by rw [hda]; exact ExpArith.lt_add_one d,
      by rwa [← hda]⟩⟩
  obtain ⟨hxa, hqx⟩ := (hev x).mp hx
  have hrank : cardMask x A ≤ q := by
    by_contra hn
    have hqrank : q < cardMask x A := not_le.mp hn
    have hxpos : 0 < x :=
      lt_of_le_of_lt zero_le (lt_of_lt_of_le hqrank (cardMask_le hI0 x A))
    obtain ⟨e, he⟩ := exists_add_of_le
      (show (1 : M) ≤ x by simpa using add_one_le_iff.mpr hxpos)
    have hex : x = e + 1 := by simpa [add_comm] using he
    have heltx : e < x := by rw [hex]; exact ExpArith.lt_add_one e
    exact hmin e heltx ((hev e).mpr ⟨lt_trans heltx hxa, by rwa [← hex]⟩)
  rcases bitM_eq_zero_or_one hI0 A x with hb | hb
  · rw [cardMask_succ hI0, hb, add_zero] at hqx
    exact (not_lt_of_ge hrank hqx).elim
  · refine ⟨x, hxa, hb, le_antisymm hrank ?_⟩
    rw [cardMask_succ hI0, hb] at hqx
    exact lt_add_one_iff.mp hqx

theorem exists_coded_enumeration (hI0 : ModelsISigma 0 M S) (a A n : M)
    (hn : n ≤ cardMask a A) :
    ∃ code < exp2 (a * n),
      (∀ i < n, seqAt a code i < a ∧ bitM A (seqAt a code i) = 1 ∧
        cardMask (seqAt a code i) A = i) ∧
      (∀ i j : M, i < j → j < n → seqAt a code i < seqAt a code j) := by
  let φ : L2Formula 4 0 :=
    .and (.lt (.var 3) (.var 0))
      (.and (bitMEqFormula (.var 1) (.var 3) .one)
        (cardMaskEqFormula (.var 3) (.var 1) (.var 2)))
  have hφ : φ.IsSigma0 :=
    .and (.lt _ _) (.and (isSigma0_bitMEqFormula _ _ _) (isSigma0_cardMaskEqFormula _ _ _))
  let v : Fin 2 → M := ![a, A]
  have hev : ∀ i x : M, φ.Holds (Fin.snoc (Fin.snoc v i) x) Fin.elim0 ↔
      x < a ∧ bitM A x = 1 ∧ cardMask x A = i := by
    intro i x
    simp only [φ, L2Formula.holds_and, L2Formula.holds_lt,
      holds_bitMEqFormula_iff hI0, holds_cardMaskEqFormula_iff hI0,
      L2Term.eval_var, L2Term.eval_one]
    rfl
  obtain ⟨code, hc, hs⟩ := exists_seq_code_of_isigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ Fin.elim0 j) a n (fun i hi ↦ by
      obtain ⟨x, hxa, hbit, hrank⟩ := exists_bit_at_rank hI0 a A i (lt_of_lt_of_le hi hn)
      exact ⟨x, lt_trans hxa (lt_exp2 a), (hev i x).mpr ⟨hxa, hbit, hrank⟩⟩)
  have hgood : ∀ i < n, seqAt a code i < a ∧ bitM A (seqAt a code i) = 1 ∧
      cardMask (seqAt a code i) A = i := fun i hi ↦ (hev i _).mp (hs i hi)
  refine ⟨code, hc, hgood, ?_⟩
  intro i j hij hjn
  by_contra hnot
  have hrank := cardMask_mono_endpoint hI0 A (not_lt.mp hnot)
  rw [(hgood j hjn).2.2, (hgood i (lt_trans hij hjn)).2.2] at hrank
  exact not_lt_of_ge hrank hij

end Pigeonhole_Principle
