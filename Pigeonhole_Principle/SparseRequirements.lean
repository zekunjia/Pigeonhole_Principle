module

public import Pigeonhole_Principle.CardinalPartitions
public import Pigeonhole_Principle.BitmaskFunction
public import Pigeonhole_Principle.CodedSetOperations
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem cardMask_le_add_of_cover (hI0 : ModelsISigma 0 M ∅) (B A C D : M)
    (hcover : ∀ x < B, bitM A x = 1 → bitM C x = 1 ∨ bitM D x = 1) :
    cardMask B A ≤ cardMask B C + cardMask B D := by
  have hdef : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ≤ B →
      cardMask (v 0) A ≤ cardMask (v 0) C + cardMask (v 0) D) :=
    ((Delta0Function.var 0).le (.const B)).imp
      ((Delta0Function.card hI0 (.var 0) (.const A)).le
        ((Delta0Function.card hI0 (.var 0) (.const C)).add
          (Delta0Function.card hI0 (.var 0) (.const D))))
  have hzero (E : M) : cardMask 0 E = 0 :=
    le_antisymm (cardMask_le hI0 0 E) zero_le
  refine hdef.induction hI0 (by simp only [Matrix.cons_val_zero, hzero, zero_add, le_refl, implies_true])
    (fun x hx hxB ↦ ?_) B le_rfl
  simp only [Matrix.cons_val_zero] at hx hxB ⊢
  have hlt : x < B := add_one_le_iff.mp hxB
  have hbit : bitM A x ≤ bitM C x + bitM D x := by
    rcases bitM_eq_zero_or_one hI0 A x with hz | ho
    · rw [hz]; exact zero_le
    · rw [ho]
      rcases hcover x hlt ho with hc | hd
      · rw [hc]; exact le_self_add
      · rw [hd]; exact le_add_self
  rw [cardMask_succ hI0, cardMask_succ hI0, cardMask_succ hI0]
  calc
    cardMask x A + bitM A x ≤
        (cardMask x C + cardMask x D) + (bitM C x + bitM D x) :=
      add_le_add (hx hlt.le) hbit
    _ = (cardMask x C + bitM C x) + (cardMask x D + bitM D x) := by ac_rfl

theorem exists_finite_union_mask (hI0 : ModelsISigma 0 M ∅) (B : M)
    (A : ℕ → M) (m : ℕ) :
    ∃ C < exp2 B,
      (∀ x < B, bitM C x = 1 ↔ ∃ j < m, bitM (A j) x = 1) ∧
      cardMask B C ≤ ∑ j ∈ Finset.range m, cardMask B (A j) := by
  induction m with
  | zero =>
    exact ⟨0, exp2_pos B, fun x _ ↦ by simp [bitM_zero], by simp [cardMask_zero hI0]⟩
  | succ m ih =>
    obtain ⟨C, _, hC, hcard⟩ := ih
    have hp : Delta0Definable (fun v : Fin 1 → M ↦
        bitM C (v 0) = 1 ∨ bitM (A m) (v 0) = 1) :=
      ((Delta0Function.bit hI0 (.const C) (.var 0)).eq (.const 1)).or
        ((Delta0Function.bit hI0 (.const (A m)) (.var 0)).eq (.const 1))
    obtain ⟨D, hD, hDs⟩ := hp.exists_bitmask hI0 B
    simp only [Matrix.cons_val_zero] at hDs
    refine ⟨D, hD, ?_, ?_⟩
    · intro x hx
      rw [hDs x hx, hC x hx]
      constructor
      · rintro (⟨j, hj, hbit⟩ | hbit)
        · exact ⟨j, Nat.lt_succ_of_lt hj, hbit⟩
        · exact ⟨m, Nat.lt_succ_self m, hbit⟩
      · rintro ⟨j, hj, hbit⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact Or.inl ⟨j, hlt, hbit⟩
        · exact Or.inr hbit
    · rw [Finset.sum_range_succ]
      exact le_trans (cardMask_le_add_of_cover hI0 B D C (A m)
        (fun x hx hbit ↦ (hDs x hx).mp hbit)) (add_le_add hcard le_rfl)

theorem geometric_budget_sum_lt (h : M) (hh : 0 < h) (c : ℕ → M)
    (hc : ∀ j : ℕ, (2 : M) ^ (j + 1) * c j ≤ h) (m : ℕ) :
    (∑ j ∈ Finset.range m, c j) < h := by
  have hinv : ∀ m : ℕ, (2 : M) ^ m * (∑ j ∈ Finset.range m, c j) + h ≤
      (2 : M) ^ m * h := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc
        (2 : M) ^ (m + 1) * (∑ j ∈ Finset.range m, c j) +
            2 ^ (m + 1) * c m + h ≤
            2 ^ (m + 1) * (∑ j ∈ Finset.range m, c j) + h + h :=
          add_le_add (add_le_add le_rfl (hc m)) le_rfl
        _ = 2 * (2 ^ m * (∑ j ∈ Finset.range m, c j) + h) := by
          rw [pow_succ]; ring
        _ ≤ 2 * (2 ^ m * h) := mul_le_mul_of_nonneg_left ih zero_le
        _ = 2 ^ (m + 1) * h := by rw [pow_succ]; ring
  have hstrict : (2 : M) ^ m * (∑ j ∈ Finset.range m, c j) < (2 : M) ^ m * h :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hh) (hinv m)
  by_contra hn
  exact not_lt_of_ge (mul_le_mul_of_nonneg_left (not_lt.mp hn) zero_le) hstrict

theorem sparse_budget_sum_lt (h : M) (hh : 0 < h) (c : ℕ → M)
    (hc : ∀ j : ℕ, ((2 ^ (j + 3) : ℕ) : M) * c j < 2 * h) (m : ℕ) :
    (∑ j ∈ Finset.range m, c j) < h := by
  apply geometric_budget_sum_lt h hh c _ m
  intro j
  have hraw := hc j
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hraw
  have hdouble : 2 * ((2 : M) ^ (j + 1) * c j) < 2 * h := by
    apply lt_of_le_of_lt _ hraw
    calc
      2 * ((2 : M) ^ (j + 1) * c j) ≤
          2 * (2 ^ (j + 1) * c j) + 2 * (2 ^ (j + 1) * c j) := le_self_add
      _ = 2 ^ (j + 3) * c j := by
        rw [show j + 3 = (j + 1) + 2 by omega, pow_add]
        ring
  by_contra hn
  have hle := mul_le_mul_of_nonneg_left (not_le.mp hn).le (zero_le : (0 : M) ≤ 2)
  exact not_lt_of_ge hle hdouble

theorem exists_avoiding_sparse_masks (hI0 : ModelsISigma 0 M ∅)
    (h : M) (hh : 0 < h) (A : M) (hA : cardMask (2 * h) A ≤ h)
    (bad : ℕ → M)
    (hbad : ∀ j : ℕ, ((2 ^ (j + 3) : ℕ) : M) * cardMask (2 * h) (bad j) < 2 * h)
    (m : ℕ) :
    ∃ x < 2 * h, bitM A x ≠ 1 ∧ ∀ j < m, bitM (bad j) x ≠ 1 := by
  obtain ⟨C, _, hC, hcard⟩ := exists_finite_union_mask hI0 (2 * h) bad m
  have hsmall : cardMask (2 * h) C < h := lt_of_le_of_lt hcard
    (sparse_budget_sum_lt h hh (fun j ↦ cardMask (2 * h) (bad j)) hbad m)
  by_contra hn
  push Not at hn
  obtain ⟨D, _, hDcard, hDfull⟩ := exists_full_mask hI0 (2 * h)
  have hcover : ∀ x < 2 * h, bitM D x = 1 → bitM A x = 1 ∨ bitM C x = 1 := by
    intro x hx _
    by_cases hbit : bitM A x = 1
    · exact Or.inl hbit
    · obtain ⟨j, hj, hbadx⟩ := hn x hx hbit
      exact Or.inr ((hC x hx).mpr ⟨j, hj, hbadx⟩)
  have hle := cardMask_le_add_of_cover hI0 (2 * h) D A C hcover
  rw [hDcard] at hle
  have hlt : cardMask (2 * h) A + cardMask (2 * h) C < 2 * h := by
    simpa only [two_mul] using add_lt_add_of_le_of_lt hA hsmall
  exact not_lt_of_ge hle hlt

theorem exists_sparse_ultrafilter (hI0 : ModelsISigma 0 M ∅)
    (h : M) (hh : 0 < h) (stage : M → M)
    (hstage : ∀ W, cardMask (2 * h) (stage W) ≤ h)
    (hmono : ∀ W V, W ≤ V → ∀ x < 2 * h,
      bitM (stage W) x = 1 → bitM (stage V) x = 1)
    (bad : ℕ → M)
    (hbad : ∀ j : ℕ, ((2 ^ (j + 3) : ℕ) : M) * cardMask (2 * h) (bad j) < 2 * h) :
    ∃ U : Ultrafilter {x : M // x < 2 * h},
      (∀ W : M, {x | bitM (stage W) x.val ≠ 1} ∈ U) ∧
      ∀ j : ℕ, {x | bitM (bad j) x.val ≠ 1} ∈ U := by
  classical
  let Q : M × ℕ → Set {x : M // x < 2 * h} := fun p ↦
    {x | bitM (stage p.1) x.val ≠ 1 ∧ ∀ j < p.2, bitM (bad j) x.val ≠ 1}
  have hQ (p : M × ℕ) : (Q p).Nonempty := by
    obtain ⟨x, hx, hs, hb⟩ := exists_avoiding_sparse_masks hI0 h hh
      (stage p.1) (hstage p.1) bad hbad p.2
    exact ⟨⟨x, hx⟩, hs, hb⟩
  let B : FilterBasis {x : M // x < 2 * h} :=
    { sets := Set.range Q
      nonempty := ⟨Q (0, 0), ⟨(0, 0), rfl⟩⟩
      inter_sets := by
        rintro _ _ ⟨⟨W, m⟩, rfl⟩ ⟨⟨V, n⟩, rfl⟩
        refine ⟨Q (max W V, max m n), ⟨(max W V, max m n), rfl⟩, ?_⟩
        intro x hx
        refine ⟨⟨fun hs ↦ hx.1 (hmono W _ (le_max_left _ _) x.val x.property hs),
          fun j hj ↦ hx.2 j (lt_of_lt_of_le hj (le_max_left _ _))⟩,
          ⟨fun hs ↦ hx.1 (hmono V _ (le_max_right _ _) x.val x.property hs),
          fun j hj ↦ hx.2 j (lt_of_lt_of_le hj (le_max_right _ _))⟩⟩ }
  have hne : Filter.NeBot B.filter := by
    refine ⟨fun hempty ↦ ?_⟩
    have he : (∅ : Set {x : M // x < 2 * h}) ∈ B.filter := by
      rw [hempty]; exact Filter.mem_bot
    obtain ⟨C, ⟨p, rfl⟩, hsub⟩ := B.mem_filter_iff.mp he
    obtain ⟨x, hx⟩ := hQ p
    exact hsub hx
  let _ : Filter.NeBot B.filter := hne
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le B.filter
  have hmem (p : M × ℕ) : Q p ∈ U :=
    hU (B.mem_filter_of_mem ⟨p, rfl⟩)
  refine ⟨U, fun W ↦ Filter.mem_of_superset (hmem (W, 0)) (fun _ hx ↦ hx.1), ?_⟩
  intro j
  exact Filter.mem_of_superset (hmem (0, j + 1))
    (fun _ hx ↦ hx.2 j (Nat.lt_succ_self j))

theorem exists_ultrafilter_satisfying_countable_requirements
    (hI0 : ModelsISigma 0 M ∅) (h : M) (hh : 0 < h) (stage : M → M)
    (hstage : ∀ W, cardMask (2 * h) (stage W) ≤ h)
    (hmono : ∀ W V, W ≤ V → ∀ x < 2 * h,
      bitM (stage W) x = 1 → bitM (stage V) x = 1)
    {R : Type*} [Countable R] (Good : R → M → Prop)
    (hgood : ∀ r : R, ∀ j : ℕ, ∃ E < exp2 (2 * h),
      ((2 ^ (j + 3) : ℕ) : M) * cardMask (2 * h) E < 2 * h ∧ Good r E) :
    ∃ U : Ultrafilter {x : M // x < 2 * h},
      (∀ W : M, {x | bitM (stage W) x.val ≠ 1} ∈ U) ∧
      ∀ r : R, ∃ E : M, Good r E ∧ {x | bitM E x.val ≠ 1} ∈ U := by
  classical
  let _ : Encodable R := Encodable.ofCountable R
  have hex (j : ℕ) : ∃ E < exp2 (2 * h),
      ((2 ^ (j + 3) : ℕ) : M) * cardMask (2 * h) E < 2 * h ∧
      ∀ r : R, Encodable.decode (α := R) j = some r → Good r E := by
    cases hdecode : Encodable.decode (α := R) j with
    | none =>
      refine ⟨0, exp2_pos _, ?_, ?_⟩
      · simpa only [cardMask_zero hI0, mul_zero] using mul_pos ExpArith.two_pos hh
      · intro r hr
        cases hr
    | some r =>
      obtain ⟨E, hE, hsmall, hG⟩ := hgood r j
      refine ⟨E, hE, hsmall, ?_⟩
      intro s hs
      exact Option.some.inj hs ▸ hG
  choose bad _hbound hsmall hGood using hex
  obtain ⟨U, hstageU, hbadU⟩ := exists_sparse_ultrafilter hI0 h hh stage hstage hmono bad hsmall
  refine ⟨U, hstageU, ?_⟩
  intro r
  exact ⟨bad (Encodable.encode r),
    hGood (Encodable.encode r) r (Encodable.encodek r), hbadU (Encodable.encode r)⟩

end Pigeonhole_Principle
