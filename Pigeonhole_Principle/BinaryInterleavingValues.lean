module

public import Pigeonhole_Principle.BinaryInterleavingRelations

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

noncomputable def interleaveValue (n a b : M) : M :=
  value (interleave n (mk n a) (mk n b))

noncomputable def columnValue (b : ℕ) (n w : M) : M :=
  value (column b (mk (2 * n) w) n)

theorem interleaveValue_lt (hI0 : ModelsISigma 0 M ∅) (n a b : M) :
    interleaveValue n a b < exp2 (2 * n) := by
  have h := valid_interleave hI0 n (mk n a) (mk n b)
  simpa only [Valid, length_interleave hI0, interleaveValue] using h

theorem columnValue_lt (hI0 : ModelsISigma 0 M ∅) (b : ℕ) (n w : M) :
    columnValue b n w < exp2 n := by
  have h := valid_column hI0 b (mk (2 * n) w) n
  simpa only [Valid, length_column hI0, columnValue] using h

theorem mk_interleave_value (hI0 : ModelsISigma 0 M ∅) (n σ τ : M) :
    mk (2 * n) (value (interleave n σ τ)) = interleave n σ τ := by
  rw [← length_interleave hI0 n σ τ, mk_length_value hI0]

theorem mk_column_value (hI0 : ModelsISigma 0 M ∅) (b : ℕ) (n σ : M) :
    mk n (value (column b σ n)) = column b σ n := by
  simpa only [length_column hI0] using mk_length_value hI0 (column b σ n)

theorem columnValue_interleaveValue_even (hI0 : ModelsISigma 0 M ∅) {n a b : M}
    (ha : a < exp2 n) : columnValue 0 n (interleaveValue n a b) = a := by
  unfold columnValue interleaveValue
  rw [mk_interleave_value hI0,
    column_interleave_even hI0 (valid_mk hI0 ha) (length_mk hI0 _ _), value_mk hI0]

theorem columnValue_interleaveValue_odd (hI0 : ModelsISigma 0 M ∅) {n a b : M}
    (hb : b < exp2 n) : columnValue 1 n (interleaveValue n a b) = b := by
  unfold columnValue interleaveValue
  rw [mk_interleave_value hI0,
    column_interleave_odd hI0 (valid_mk hI0 hb) (length_mk hI0 _ _), value_mk hI0]

theorem interleaveValue_columnValues (hI0 : ModelsISigma 0 M ∅) {n w : M}
    (hw : w < exp2 (2 * n)) :
    interleaveValue n (columnValue 0 n w) (columnValue 1 n w) = w := by
  unfold interleaveValue columnValue
  rw [mk_column_value hI0, mk_column_value hI0,
    interleave_columns hI0 (valid_mk hI0 hw) (length_mk hI0 _ _), value_mk hI0]

theorem interleaveValue_injective (hI0 : ModelsISigma 0 M ∅) {n a b a' b' : M}
    (ha : a < exp2 n) (hb : b < exp2 n)
    (ha' : a' < exp2 n) (hb' : b' < exp2 n)
    (h : interleaveValue n a b = interleaveValue n a' b') : a = a' ∧ b = b' := by
  constructor
  · simpa only [columnValue_interleaveValue_even hI0 ha,
      columnValue_interleaveValue_even hI0 ha'] using congrArg (columnValue 0 n) h
  · simpa only [columnValue_interleaveValue_odd hI0 hb,
      columnValue_interleaveValue_odd hI0 hb'] using congrArg (columnValue 1 n) h

theorem columnValue_definable (hI0 : ModelsISigma 0 M ∅) (b : ℕ) :
    Delta0Function (fun v : Fin 2 → M ↦ columnValue b (v 0) (v 1)) :=
  .unpairRight hI0 ((column_definable hI0 b).binary_comp (.var 0)
    (.pair hI0 ((Delta0Function.const 2).mul (.var 0)) (.var 1)))

theorem interleaveValue_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 3 → M ↦ interleaveValue (v 0) (v 1) (v 2)) := by
  apply Delta0Function.unpairRight hI0
  exact (interleave_definable hI0).comp
    ![(fun v : Fin 3 → M ↦ v 0), (fun v ↦ mk (v 0) (v 1)), (fun v ↦ mk (v 0) (v 2))]
    (by
      intro i
      fin_cases i
      · exact .var 0
      · exact .pair hI0 (.var 0) (.var 1)
      · exact .pair hI0 (.var 0) (.var 2))

end Pigeonhole_Principle.BinaryString
