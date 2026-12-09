module

public import Pigeonhole_Principle.InternalCardinality
public import Pigeonhole_Principle.BoundedComprehension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem exists_least_bit (hI0 : ModelsISigma 0 M S) (B A : M)
    (hpos : 0 < cardMask B A) :
    ∃ x < B, bitM A x = 1 ∧ ∀ t < x, bitM A t = 0 := by
  obtain ⟨x, hx, hbit, hrank⟩ := exists_bit_at_rank hI0 B A 0 hpos
  refine ⟨x, hx, hbit, ?_⟩
  intro t ht
  rcases bitM_eq_zero_or_one hI0 A t with hzero | hone
  · exact hzero
  · have hlt := cardMask_lt_of_bit hI0 ht hone
    rw [hrank] at hlt
    exact (not_lt_of_ge zero_le hlt).elim

theorem exists_delete_bit (hI0 : ModelsISigma 0 M S) (B A x : M)
    (_hA : A < exp2 B) (hx : x < B) (hbit : bitM A x = 1) :
    ∃ D < exp2 B, cardMask B D + 1 = cardMask B A ∧
      ∀ t < B, bitM D t = 1 ↔ bitM A t = 1 ∧ t ≠ x := by
  let φ : L2Formula 3 0 :=
    .and (bitMEqFormula (.var 0) (.var 2) .one)
      (.not (.eq (.var 2) (.var 1)))
  have hφ : φ.IsSigma0 :=
    .and (isSigma0_bitMEqFormula _ _ _) (.not (.eq _ _))
  let v : Fin 2 → M := ![A, x]
  have hev (t : M) : φ.Holds (Fin.snoc v t) Fin.elim0 ↔
      bitM A t = 1 ∧ t ≠ x := by
    simp only [φ, L2Formula.holds_and, L2Formula.holds_not,
      L2Formula.holds_eq, holds_bitMEqFormula_iff hI0,
      L2Term.eval_var, L2Term.eval_one]
    rfl
  obtain ⟨D, hD, hbits⟩ := exists_bitmask_of_sigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ j.elim0) B
  have hbits' : ∀ t < B, bitM D t = 1 ↔ bitM A t = 1 ∧ t ≠ x :=
    fun t ht ↦ (hbits t ht).trans (hev t)
  have hDx : bitM D x = 0 := by
    rcases bitM_eq_zero_or_one hI0 D x with hz | ho
    · exact hz
    · exact ((hbits' x hx).mp ho).2 rfl |>.elim
  obtain ⟨_, hset, hother⟩ := bitM_add_exp2 hI0 hx hD hDx
  have heq : cardMask B (D + exp2 x) = cardMask B A := by
    apply cardMask_congr hI0 B
    intro t ht
    by_cases htx : t = x
    · subst t
      rw [hset, hbit]
    · rw [hother t htx]
      rcases bitM_eq_zero_or_one hI0 A t with hz | ho
      · rcases bitM_eq_zero_or_one hI0 D t with hDz | hDo
        · exact hDz.trans hz.symm
        · have h := ((hbits' t ht).mp hDo).1
          exact (zero_ne_one (hz.symm.trans h)).elim
      · exact ((hbits' t ht).mpr ⟨ho, htx⟩).trans ho.symm
  exact ⟨D, hD, (cardMask_add_exp2 hI0 hx hD hDx).symm.trans heq, hbits'⟩

theorem exists_delete_least_bit (hI0 : ModelsISigma 0 M S) (B A : M)
    (hA : A < exp2 B) (hpos : 0 < cardMask B A) :
    ∃ x < B, bitM A x = 1 ∧ ∃ D < exp2 B,
      cardMask B D + 1 = cardMask B A ∧
      ∀ t < B, bitM D t = 1 ↔ bitM A t = 1 ∧ x < t := by
  obtain ⟨x, hx, hbit, hmin⟩ := exists_least_bit hI0 B A hpos
  obtain ⟨D, hD, hcard, hbits⟩ := exists_delete_bit hI0 B A x hA hx hbit
  refine ⟨x, hx, hbit, D, hD, hcard, ?_⟩
  intro t ht
  rw [hbits t ht]
  constructor
  · rintro ⟨hAt, htx⟩
    refine ⟨hAt, ?_⟩
    rcases lt_or_gt_of_ne htx with hlt | hgt
    · exact (zero_ne_one ((hmin t hlt).symm.trans hAt)).elim
    · exact hgt
  · rintro ⟨hAt, hxt⟩
    exact ⟨hAt, ne_of_gt hxt⟩

theorem insert_bit (hI0 : ModelsISigma 0 M S) (B A x : M)
    (hA : A < exp2 B) (hx : x < B) (hbit : bitM A x = 0) :
    A + exp2 x < exp2 B ∧ cardMask B (A + exp2 x) = cardMask B A + 1 ∧
      ∀ t : M, bitM (A + exp2 x) t = 1 ↔ t = x ∨ bitM A t = 1 := by
  obtain ⟨hbound, hset, hother⟩ := bitM_add_exp2 hI0 hx hA hbit
  refine ⟨hbound, cardMask_add_exp2 hI0 hx hA hbit, ?_⟩
  intro t
  by_cases htx : t = x
  · simp only [htx, hset, true_or, eq_self]
  · rw [hother t htx]
    simp only [htx, false_or]

theorem cardMask_eq_endpoint_of_all_bits (hI0 : ModelsISigma 0 M S) (B A : M)
    (hbits : ∀ x < B, bitM A x = 1) : cardMask B A = B := by
  let φ : L2Formula 2 0 := .eq (.var 1) (.var 0)
  have hφ : φ.IsSigma0 := .eq _ _
  have hev (x y : M) : φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) y) Fin.elim0 ↔
      y = x := by rfl
  obtain ⟨c, _, hc⟩ := exists_seq_code_of_isigma0 hI0 φ hφ Fin.elim0 Fin.elim0
    (fun j ↦ j.elim0) (B + 1) (B + 1)
    (fun x hx ↦ ⟨x, lt_trans hx (lt_exp2 (B + 1)), (hev x x).mpr rfl⟩)
  have hseq (x : M) (hx : x < B + 1) : seqAt (B + 1) c x = x :=
    (hev x _).mp (hc x hx)
  have hzero : seqAt (B + 1) c 0 = 0 := hseq 0 (by
    exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one B))
  have hstep : ∀ i < B,
      seqAt (B + 1) c (i + 1) = seqAt (B + 1) c i + bitM A i := by
    intro i hi
    rw [hseq (i + 1) (add_lt_add_left hi 1),
      hseq i (lt_trans hi (ExpArith.lt_add_one B)), hbits i hi]
  rw [cardMask_eq_of_recurrence hI0 B A (B + 1) c hzero hstep,
    hseq B (ExpArith.lt_add_one B)]

theorem exists_full_mask (hI0 : ModelsISigma 0 M S) (B : M) :
    ∃ A < exp2 B, cardMask B A = B ∧ ∀ x < B, bitM A x = 1 := by
  let φ : L2Formula 1 0 := .eq (.var 0) (.var 0)
  have hφ : φ.IsSigma0 := .eq _ _
  obtain ⟨A, hA, hbits⟩ := exists_bitmask_of_sigma0 hI0 φ hφ Fin.elim0 Fin.elim0
    (fun j ↦ j.elim0) B
  have hone : ∀ x < B, bitM A x = 1 := by
    intro x hx
    apply (hbits x hx).mpr
    rfl
  exact ⟨A, hA, cardMask_eq_endpoint_of_all_bits hI0 B A hone, hone⟩

end Pigeonhole_Principle
