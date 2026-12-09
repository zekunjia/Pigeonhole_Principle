module

public import Pigeonhole_Principle.UniformBinaryStrings
public import Pigeonhole_Principle.UniformBoundedDivision
public import Pigeonhole_Principle.OracleSetJoin

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

universe u

namespace InterleaveUniform

noncomputable def columnBits (b : ℕ) : UniformBoundedPredicate.{u} 3 :=
  let x : UniformBoundedFunction.{u} 3 :=
    (UniformBoundedFunction.var 0).subM ((UniformBoundedFunction.var 2).add (.const 1))
  .eq (Uniform.bit (.var 1)
    (((UniformBoundedFunction.const 2).mul x).add (.const b))) (.const 1)

noncomputable def columnMask (b : ℕ) : UniformBoundedFunction.{u} 2 :=
  Classical.choose ((columnBits.{u} b).exists_mask (.var 0))

noncomputable def columnFunction (b : ℕ) : UniformBoundedFunction.{u} 2 :=
  Uniform.mk (.var 0) (columnMask b)

noncomputable def position : UniformBoundedFunction.{u} 4 :=
  ((UniformBoundedFunction.const 2).mul (.var 0)).subM
    ((UniformBoundedFunction.var 3).add (.const 1))

noncomputable def coordinate : UniformBoundedFunction.{u} 4 := position.divM (.const 2)

noncomputable def interleaveBits : UniformBoundedPredicate.{u} 4 :=
  ((UniformBoundedPredicate.eq position ((UniformBoundedFunction.const 2).mul coordinate)).and
    (.eq (Uniform.bit (.var 1) coordinate) (.const 1))).or
  ((UniformBoundedPredicate.eq position
    (((UniformBoundedFunction.const 2).mul coordinate).add (.const 1))).and
      (.eq (Uniform.bit (.var 2) coordinate) (.const 1)))

noncomputable def interleaveMask : UniformBoundedFunction.{u} 3 :=
  Classical.choose (interleaveBits.{u}.exists_mask
    ((UniformBoundedFunction.const 2).mul (.var 0)))

noncomputable def interleaveFunction : UniformBoundedFunction.{u} 3 :=
  Uniform.mk ((UniformBoundedFunction.const 2).mul (.var 0)) interleaveMask

end InterleaveUniform

variable {M : Type u} [ExpArith M]

noncomputable def column (b : ℕ) (σ n : M) : M :=
  mk n ((InterleaveUniform.columnMask.{u} b).eval ![n, σ])

noncomputable def interleave (n σ τ : M) : M :=
  mk (2 * n) (InterleaveUniform.interleaveMask.{u}.eval ![n, σ, τ])

theorem columnMask_spec (hI0 : ModelsISigma 0 M ∅) (b : ℕ) (σ n : M) :
    (InterleaveUniform.columnMask.{u} b).eval ![n, σ] < exp2 n ∧
      ∀ j < n, bitM ((InterleaveUniform.columnMask.{u} b).eval ![n, σ]) j = 1 ↔
        bit σ (2 * reverseIndex n j + (b : M)) = 1 := by
  have h := Classical.choose_spec
    ((InterleaveUniform.columnBits.{u} b).exists_mask (.var 0)) hI0 ![n, σ]
  simpa [InterleaveUniform.columnMask, InterleaveUniform.columnBits,
    Uniform.eval_bit, reverseIndex] using h

theorem length_column (hI0 : ModelsISigma 0 M ∅) (b : ℕ) (σ n : M) :
    length (column b σ n) = n := length_mk hI0 _ _

theorem valid_column (hI0 : ModelsISigma 0 M ∅) (b : ℕ) (σ n : M) :
    Valid (column b σ n) := valid_mk hI0 (columnMask_spec hI0 b σ n).1

theorem bit_eq_of_one_iff (hI0 : ModelsISigma 0 M ∅) {σ τ x y : M}
    (h : bit σ x = 1 ↔ bit τ y = 1) : bit σ x = bit τ y := by
  rcases bitM_eq_zero_or_one hI0 (value σ) (reverseIndex (length σ) x) with hs | hs <;>
    rcases bitM_eq_zero_or_one hI0 (value τ) (reverseIndex (length τ) y) with ht | ht <;>
      simp_all [bit]

theorem bit_column (hI0 : ModelsISigma 0 M ∅) (b : ℕ) (σ n x : M) (hx : x < n) :
    bit (column b σ n) x = bit σ (2 * x + (b : M)) := by
  apply bit_eq_of_one_iff hI0
  change bitM (value (mk n ((InterleaveUniform.columnMask.{u} b).eval ![n, σ])))
    (reverseIndex (length (column b σ n)) x) = 1 ↔ _
  rw [value_mk hI0, length_column hI0,
    (columnMask_spec hI0 b σ n).2 _ (reverseIndex_lt hx), reverseIndex_invol hx]

theorem interleaveMask_spec (hI0 : ModelsISigma 0 M ∅) (n σ τ : M) :
    InterleaveUniform.interleaveMask.{u}.eval ![n, σ, τ] < exp2 (2 * n) ∧
      ∀ j < 2 * n,
        bitM (InterleaveUniform.interleaveMask.{u}.eval ![n, σ, τ]) j = 1 ↔
          (reverseIndex (2 * n) j = 2 * divM (reverseIndex (2 * n) j) 2 ∧
            bit σ (divM (reverseIndex (2 * n) j) 2) = 1) ∨
          (reverseIndex (2 * n) j = 2 * divM (reverseIndex (2 * n) j) 2 + 1 ∧
            bit τ (divM (reverseIndex (2 * n) j) 2) = 1) := by
  have h := Classical.choose_spec (InterleaveUniform.interleaveBits.{u}.exists_mask
    ((UniformBoundedFunction.const 2).mul (.var 0))) hI0 ![n, σ, τ]
  simpa [InterleaveUniform.interleaveMask, InterleaveUniform.interleaveBits,
    InterleaveUniform.position, InterleaveUniform.coordinate,
    Uniform.eval_bit, reverseIndex] using h

theorem length_interleave (hI0 : ModelsISigma 0 M ∅) (n σ τ : M) :
    length (interleave n σ τ) = 2 * n := length_mk hI0 _ _

theorem valid_interleave (hI0 : ModelsISigma 0 M ∅) (n σ τ : M) :
    Valid (interleave n σ τ) := valid_mk hI0 (interleaveMask_spec hI0 n σ τ).1

theorem odd_lt_double {x n : M} (hx : x < n) : 2 * x + 1 < 2 * n := by
  have h12 : (1 : M) < 2 := by
    simpa only [one_add_one_eq_two] using ExpArith.lt_add_one (1 : M)
  calc
    2 * x + 1 < 2 * x + 2 := add_lt_add_right h12 _
    _ = 2 * (x + 1) := by ring
    _ ≤ 2 * n := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hx) zero_le

theorem bit_interleave_even (hI0 : ModelsISigma 0 M ∅) (n σ τ x : M) (hx : x < n) :
    bit (interleave n σ τ) (2 * x) = bit σ x := by
  apply bit_eq_of_one_iff hI0
  have h2x : 2 * x < 2 * n := mul_lt_mul_of_pos_left hx ExpArith.two_pos
  have hd : divM (2 * x) 2 = x :=
    (divM_eq_and_modM_eq (q := x) (r := 0) (by simp) ExpArith.two_pos).1
  change bitM (value (mk (2 * n) (InterleaveUniform.interleaveMask.{u}.eval ![n, σ, τ])))
    (reverseIndex (length (interleave n σ τ)) (2 * x)) = 1 ↔ _
  rw [value_mk hI0, length_interleave hI0,
    (interleaveMask_spec hI0 n σ τ).2 _ (reverseIndex_lt h2x), reverseIndex_invol h2x, hd]
  simp [ne_of_lt (ExpArith.lt_add_one (2 * x))]

theorem bit_interleave_odd (hI0 : ModelsISigma 0 M ∅) (n σ τ x : M) (hx : x < n) :
    bit (interleave n σ τ) (2 * x + 1) = bit τ x := by
  apply bit_eq_of_one_iff hI0
  have h2x := odd_lt_double hx
  have h12 : (1 : M) < 2 := by
    simpa only [one_add_one_eq_two] using ExpArith.lt_add_one (1 : M)
  have hd : divM (2 * x + 1) 2 = x :=
    (divM_eq_and_modM_eq (q := x) (r := 1) rfl h12).1
  change bitM (value (mk (2 * n) (InterleaveUniform.interleaveMask.{u}.eval ![n, σ, τ])))
    (reverseIndex (length (interleave n σ τ)) (2 * x + 1)) = 1 ↔ _
  rw [value_mk hI0, length_interleave hI0,
    (interleaveMask_spec hI0 n σ τ).2 _ (reverseIndex_lt h2x), reverseIndex_invol h2x, hd]
  simp [ne_of_gt (ExpArith.lt_add_one (2 * x))]

theorem column_definable (hI0 : ModelsISigma 0 M ∅) (b : ℕ) :
    Delta0Function (fun v : Fin 2 → M ↦ column b (v 1) (v 0)) := by
  apply ((InterleaveUniform.columnFunction.{u} b).delta0 hI0).congr
  intro v
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp only [InterleaveUniform.columnFunction, Uniform.eval_mk,
    UniformBoundedFunction.eval_var, column, hv]

theorem interleave_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 3 → M ↦ interleave (v 0) (v 1) (v 2)) := by
  apply (InterleaveUniform.interleaveFunction.{u}.delta0 hI0).congr
  intro v
  have hv : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
  simp only [InterleaveUniform.interleaveFunction, Uniform.eval_mk,
    UniformBoundedFunction.eval_mul, UniformBoundedFunction.eval_const,
    Nat.cast_ofNat, UniformBoundedFunction.eval_var, interleave, hv]

end Pigeonhole_Principle.BinaryString
