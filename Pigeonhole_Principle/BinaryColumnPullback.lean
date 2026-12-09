module

public import Pigeonhole_Principle.BinaryHalfLength
public import Pigeonhole_Principle.BinaryInterleavingBounds
public import Pigeonhole_Principle.OracleDefinablePrograms

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

namespace BinaryString

def paritySet (b : ℕ) (R : Set M) : Set M := {x | 2 * x + (b : M) ∈ R}

@[simp] theorem paritySet_zero (R : Set M) : paritySet 0 R = OracleEven R := by
  ext x
  simp only [paritySet, OracleEven, Set.mem_ofPred_eq, Nat.cast_zero, add_zero]

@[simp] theorem paritySet_one (R : Set M) : paritySet 1 R = OracleOdd R := by
  ext x
  simp only [paritySet, OracleOdd, Set.mem_ofPred_eq, Nat.cast_one]

theorem column_prefixSet (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {ρ n : M} {R : Set M}
    (hρ : PrefixSet ρ R) (hlen : 2 * n ≤ length ρ) :
    PrefixSet (column b ρ n) (paritySet b R) := by
  rcases hb with rfl | rfl
  · simpa only [paritySet_zero] using column_even_prefixSet hI0 hρ hlen
  · simpa only [paritySet_one] using column_odd_prefixSet hI0 hρ hlen

theorem Amenable.parity (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {R : Set M} (hR : Amenable R) : Amenable (paritySet b R) := by
  intro n
  obtain ⟨ρ, hlen, hρ⟩ := hR (2 * n)
  exact ⟨column b ρ n, length_column hI0 _ _ _, column_prefixSet hI0 hb hρ hlen.ge⟩

theorem exists_column_lift_mask (hI0 : ModelsISigma 0 M ∅) (b : ℕ) (n A : M) :
    ∃ U < exp2 (exp2 (2 * n)), ∀ w < exp2 (2 * n),
      bitM U w = 1 ↔ bitM A (columnValue b n w) = 1 := by
  have hc : Delta0Function (fun v : Fin 1 → M ↦ columnValue b n (v 0)) :=
    (columnValue_definable hI0 b).binary_comp (.const n) (.var 0)
  exact ((Delta0Function.bit hI0 (.const A) hc).eq (.const 1)).exists_bitmask hI0 _

theorem column_lift_card (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {n A U : M}
    (hU : ∀ w < exp2 (2 * n), bitM U w = 1 ↔ bitM A (columnValue b n w) = 1) :
    cardMask (exp2 (2 * n)) U = exp2 n * cardMask (exp2 n) A := by
  obtain ⟨F, _hF, hcardF, hfull⟩ := exists_full_mask hI0 (exp2 n)
  rcases hb with rfl | rfl
  · have hrect : ∀ w < exp2 (2 * n), bitM U w = 1 ↔
        bitM A (columnValue 0 n w) = 1 ∧ bitM F (columnValue 1 n w) = 1 := by
      intro w hw
      rw [hU w hw, hfull _ (columnValue_lt hI0 _ _ _)]
      simp
    rw [interleave_rectangle_card hI0 hrect, hcardF, mul_comm]
  · have hrect : ∀ w < exp2 (2 * n), bitM U w = 1 ↔
        bitM F (columnValue 0 n w) = 1 ∧ bitM A (columnValue 1 n w) = 1 := by
      intro w hw
      rw [hU w hw, hfull _ (columnValue_lt hI0 _ _ _)]
      simp
    rw [interleave_rectangle_card hI0 hrect, hcardF]

end BinaryString

namespace BinaryTree

def ColumnTree (b : ℕ) (T : M → Prop) (η : M) : Prop :=
  Valid η ∧ T (column b η (halfLength η))

def ColumnArray (b : ℕ) (T : M → M → M → Prop) (i j η : M) : Prop :=
  ColumnTree b (T i j) η

theorem IsTree.column (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {T : M → Prop} (hT : IsTree T) : IsTree (ColumnTree b T) := by
  intro η hη
  refine ⟨hη.1, fun τ hτ ↦ ⟨hτ.1, ?_⟩⟩
  exact (hT _ hη.2).2 _ (column_halfLength_prefix hI0 hb hτ)

theorem IsPath.column_pullback (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {T : M → Prop} {R : Set M}
    (hR : Amenable R) (hT : IsPath T (paritySet b R)) : IsPath (ColumnTree b T) R :=
  ⟨hR, fun η hη ↦ ⟨hη.1, hT.2 _ (column_prefixSet hI0 hb hη (double_halfLength_le hI0 η))⟩⟩

theorem ArrayBounds.column (hI0 : ModelsISigma 0 M ∅) {b : ℕ}
    (hb : b = 0 ∨ b = 1) {T : M → M → M → Prop}
    (hT : ArrayBounds T) : ArrayBounds (ColumnArray b T) := by
  refine ⟨fun i j ↦ (hT.1 i j).column hI0 hb, ?_⟩
  intro i d
  obtain ⟨n, A, hA, hbound⟩ := hT.2 i d
  obtain ⟨U, hUb, hU⟩ := exists_column_lift_mask hI0 b n A
  refine ⟨2 * n, U, ⟨hUb, ?_⟩, ?_⟩
  · intro w hw
    rw [hU w hw, hA.2 _ (columnValue_lt hI0 _ _ _)]
    have hhalf : halfLength (mk (2 * n) w) = n :=
      halfLength_of_length_double hI0 (length_mk hI0 _ _)
    have hcode : mk n (columnValue b n w) = BinaryString.column b (mk (2 * n) w) n :=
      mk_column_value hI0 b n _
    apply exists_congr
    intro j
    change (j < d + 1 ∧ T i j (mk n (columnValue b n w))) ↔
      j < d + 1 ∧ Valid (mk (2 * n) w) ∧ T i j (BinaryString.column b (mk (2 * n) w) (halfLength (mk (2 * n) w)))
    rw [hhalf, hcode, and_iff_right (valid_mk hI0 hw)]
  · rw [column_lift_card hI0 hb hU]
    calc
      exp2 i * (exp2 n * cardMask (exp2 n) A) =
          exp2 n * (exp2 i * cardMask (exp2 n) A) := by ring
      _ ≤ exp2 n * exp2 n := mul_le_mul_of_nonneg_left hbound zero_le
      _ = exp2 (2 * n) := by rw [← exp2_add, ← two_mul]

theorem columnArray_definable (hI0 : ModelsISigma 0 M ∅) (b : ℕ)
    {Z : Set M} {T : M → M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ T (v 0) (v 1) (v 2))) :
    OracleDelta0Definable Z (fun v : Fin 3 → M ↦ ColumnArray b T (v 0) (v 1) (v 2)) := by
  have hhalf : Delta0Function (fun v : Fin 3 → M ↦ halfLength (v 2)) :=
    (halfLength_definable hI0).reindex ![2]
  have hcol : Delta0Function (fun v : Fin 3 → M ↦ column b (v 2) (halfLength (v 2))) :=
    (column_definable hI0 b).binary_comp hhalf (.var 2)
  have hvalid : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ Valid (v 2)) :=
    .of_delta0 ((valid_definable hI0).reindex ![2])
  exact hvalid.and (hT.comp
    ![(fun v : Fin 3 → M ↦ v 0), (fun v ↦ v 1), (fun v ↦ column b (v 2) (halfLength (v 2)))]
    (by intro i; fin_cases i; exact .var 0; exact .var 1; exact hcol))

end BinaryTree

end Pigeonhole_Principle
