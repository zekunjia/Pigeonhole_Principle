module

public import Pigeonhole_Principle.BinaryInterleavingCoding

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem even_or_odd_lt_double (hI0 : ModelsISigma 0 M ∅) {x n : M}
    (hx : x < 2 * n) : ∃ i < n, x = 2 * i ∨ x = 2 * i + 1 := by
  have hd := mul_divM_add_modM hI0 (a := x) ExpArith.two_pos
  have hq : divM x 2 < n := by
    apply lt_of_mul_lt_mul_left (a := (2 : M)) _ zero_le
    exact lt_of_le_of_lt (le_trans le_self_add hd.le) hx
  have hr : modM x 2 ≤ 1 := by
    apply lt_add_one_iff.mp
    simpa only [one_add_one_eq_two] using modM_lt hI0 (a := x) ExpArith.two_pos
  refine ⟨divM x 2, hq, ?_⟩
  rcases lt_or_eq_of_le hr with hr | hr
  · have hz : modM x 2 = 0 := le_antisymm
      (lt_add_one_iff.mp (by simpa only [zero_add] using hr)) zero_le
    exact Or.inl (by simpa only [hz, add_zero] using hd.symm)
  · exact Or.inr (by simpa only [hr] using hd.symm)

theorem column_interleave_even (hI0 : ModelsISigma 0 M ∅) {n σ τ : M}
    (hσ : Valid σ) (hlen : length σ = n) :
    column 0 (interleave n σ τ) n = σ := by
  apply ext hI0 (valid_column hI0 _ _ _) hσ ((length_column hI0 _ _ _).trans hlen.symm)
  intro x hx
  have hxn : x < n := by simpa only [length_column hI0] using hx
  rw [bit_column hI0 _ _ _ _ hxn, Nat.cast_zero, add_zero, bit_interleave_even hI0 _ _ _ _ hxn]

theorem column_interleave_odd (hI0 : ModelsISigma 0 M ∅) {n σ τ : M}
    (hτ : Valid τ) (hlen : length τ = n) :
    column 1 (interleave n σ τ) n = τ := by
  apply ext hI0 (valid_column hI0 _ _ _) hτ ((length_column hI0 _ _ _).trans hlen.symm)
  intro x hx
  have hxn : x < n := by simpa only [length_column hI0] using hx
  rw [bit_column hI0 _ _ _ _ hxn, Nat.cast_one, bit_interleave_odd hI0 _ _ _ _ hxn]

theorem interleave_columns (hI0 : ModelsISigma 0 M ∅) {n ρ : M}
    (hρ : Valid ρ) (hlen : length ρ = 2 * n) :
    interleave n (column 0 ρ n) (column 1 ρ n) = ρ := by
  apply ext hI0 (valid_interleave hI0 _ _ _) hρ
    ((length_interleave hI0 _ _ _).trans hlen.symm)
  intro x hx
  have hxn : x < 2 * n := by simpa only [length_interleave hI0] using hx
  obtain ⟨i, hi, h | h⟩ := even_or_odd_lt_double hI0 hxn
  · rw [h, bit_interleave_even hI0 _ _ _ _ hi, bit_column hI0 _ _ _ _ hi,
      Nat.cast_zero, add_zero]
  · rw [h, bit_interleave_odd hI0 _ _ _ _ hi, bit_column hI0 _ _ _ _ hi,
      Nat.cast_one]

theorem interleave_injective (hI0 : ModelsISigma 0 M ∅) {n σ τ σ' τ' : M}
    (hσ : Valid σ) (hτ : Valid τ) (hσ' : Valid σ') (hτ' : Valid τ')
    (hlσ : length σ = n) (hlτ : length τ = n)
    (hlσ' : length σ' = n) (hlτ' : length τ' = n)
    (heq : interleave n σ τ = interleave n σ' τ') : σ = σ' ∧ τ = τ' := by
  constructor
  · simpa only [column_interleave_even hI0 hσ hlσ,
      column_interleave_even hI0 hσ' hlσ'] using congrArg (fun ρ ↦ column 0 ρ n) heq
  · simpa only [column_interleave_odd hI0 hτ hlτ,
      column_interleave_odd hI0 hτ' hlτ'] using congrArg (fun ρ ↦ column 1 ρ n) heq

theorem column_even_prefixSet (hI0 : ModelsISigma 0 M ∅) {ρ n : M} {R : Set M}
    (hρ : PrefixSet ρ R) (hlen : 2 * n ≤ length ρ) :
    PrefixSet (column 0 ρ n) (OracleEven R) := by
  refine ⟨valid_column hI0 _ _ _, fun x hx ↦ ?_⟩
  have hxn : x < n := by simpa only [length_column hI0] using hx
  rw [bit_column hI0 _ _ _ _ hxn, Nat.cast_zero, add_zero]
  exact hρ.2 _ (lt_of_lt_of_le (mul_lt_mul_of_pos_left hxn ExpArith.two_pos) hlen)

theorem column_odd_prefixSet (hI0 : ModelsISigma 0 M ∅) {ρ n : M} {R : Set M}
    (hρ : PrefixSet ρ R) (hlen : 2 * n ≤ length ρ) :
    PrefixSet (column 1 ρ n) (OracleOdd R) := by
  refine ⟨valid_column hI0 _ _ _, fun x hx ↦ ?_⟩
  have hxn : x < n := by simpa only [length_column hI0] using hx
  rw [bit_column hI0 _ _ _ _ hxn, Nat.cast_one]
  exact hρ.2 _ (lt_of_lt_of_le (odd_lt_double hxn) hlen)

theorem column_prefix (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {ρ ρ' n m : M}
    (hρ : Prefix ρ ρ') (hnm : n ≤ m) (hlen : 2 * n ≤ length ρ) :
    Prefix (column b ρ n) (column b ρ' m) := by
  refine ⟨valid_column hI0 _ _ _, valid_column hI0 _ _ _, ?_, ?_⟩
  · simpa only [length_column hI0] using hnm
  · intro x hx
    have hxn : x < n := by simpa only [length_column hI0] using hx
    rw [bit_column hI0 _ _ _ _ hxn, bit_column hI0 _ _ _ _ (lt_of_lt_of_le hxn hnm)]
    apply hρ.2.2.2
    rcases hb with rfl | rfl
    · simpa only [Nat.cast_zero, add_zero] using
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hxn ExpArith.two_pos) hlen
    · simpa only [Nat.cast_one] using lt_of_lt_of_le (odd_lt_double hxn) hlen

theorem interleave_prefixSet_columns_iff (hI0 : ModelsISigma 0 M ∅)
    {n σ τ : M} {R : Set M} (hσ : Valid σ) (hτ : Valid τ)
    (hlσ : length σ = n) (hlτ : length τ = n) :
    PrefixSet (interleave n σ τ) R ↔
      PrefixSet σ (OracleEven R) ∧ PrefixSet τ (OracleOdd R) := by
  constructor
  · intro h
    have hlen : 2 * n ≤ length (interleave n σ τ) := (length_interleave hI0 _ _ _).ge
    simpa only [column_interleave_even hI0 hσ hlσ,
      column_interleave_odd hI0 hτ hlτ] using
      And.intro (column_even_prefixSet hI0 h hlen) (column_odd_prefixSet hI0 h hlen)
  · rintro ⟨hA, hB⟩
    refine ⟨valid_interleave hI0 _ _ _, fun x hx ↦ ?_⟩
    have hxn : x < 2 * n := by simpa only [length_interleave hI0] using hx
    obtain ⟨i, hi, h | h⟩ := even_or_odd_lt_double hI0 hxn
    · rw [h, bit_interleave_even hI0 _ _ _ _ hi]
      exact hA.2 i (by simpa only [hlσ] using hi)
    · rw [h, bit_interleave_odd hI0 _ _ _ _ hi]
      exact hB.2 i (by simpa only [hlτ] using hi)

theorem interleave_prefixSet_join_iff (hI0 : ModelsISigma 0 M ∅)
    {n σ τ : M} {A B : Set M} (hσ : Valid σ) (hτ : Valid τ)
    (hlσ : length σ = n) (hlτ : length τ = n) :
    PrefixSet (interleave n σ τ) (OracleSetJoin A B) ↔
      PrefixSet σ A ∧ PrefixSet τ B := by
  simpa only [oracleEven_join, oracleOdd_join] using
    interleave_prefixSet_columns_iff hI0 (R := OracleSetJoin A B) hσ hτ hlσ hlτ

theorem interleave_prefix (hI0 : ModelsISigma 0 M ∅) {n m σ τ σ' τ' : M}
    (hnm : n ≤ m) (hσ : Prefix σ σ') (hτ : Prefix τ τ')
    (hlσ : length σ = n) (hlτ : length τ = n) :
    Prefix (interleave n σ τ) (interleave m σ' τ') := by
  refine ⟨valid_interleave hI0 _ _ _, valid_interleave hI0 _ _ _, ?_, ?_⟩
  · simpa only [length_interleave hI0] using mul_le_mul_of_nonneg_left hnm (zero_le : (0 : M) ≤ 2)
  · intro x hx
    have hxn : x < 2 * n := by simpa only [length_interleave hI0] using hx
    obtain ⟨i, hi, h | h⟩ := even_or_odd_lt_double hI0 hxn
    · rw [h, bit_interleave_even hI0 _ _ _ _ hi,
        bit_interleave_even hI0 _ _ _ _ (lt_of_lt_of_le hi hnm)]
      exact hσ.2.2.2 i (by simpa only [hlσ] using hi)
    · rw [h, bit_interleave_odd hI0 _ _ _ _ hi,
        bit_interleave_odd hI0 _ _ _ _ (lt_of_lt_of_le hi hnm)]
      exact hτ.2.2.2 i (by simpa only [hlτ] using hi)

end Pigeonhole_Principle.BinaryString
