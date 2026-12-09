module

public import Pigeonhole_Principle.OracleTuringPrograms
public import Pigeonhole_Principle.PairBoundArithmetic

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

@[ext] structure Tape (M : Type*) where
  left : M
  right : M

inductive Direction where
  | left | right | stay
  deriving DecidableEq

abbrev Symbol := Fin 4

variable {M : Type u} [ExpArith M]

noncomputable def Tape.read (t : Tape M) : M := modM t.right 4

noncomputable def Tape.act (t : Tape M) (b : Symbol) : Direction → Tape M
  | .right => ⟨4 * t.left + (b.val : M), divM t.right 4⟩
  | .left => ⟨divM t.left 4,
      4 * (4 * divM t.right 4 + (b.val : M)) + modM t.left 4⟩
  | .stay => ⟨t.left, 4 * divM t.right 4 + (b.val : M)⟩

noncomputable def marked (x : M) : M := subM (exp2 (2 * x + 1)) 1

noncomputable def unary (x : M) : Tape M := ⟨marked x, 0⟩

@[simp] theorem marked_zero : marked (0 : M) = 1 := by
  simp only [marked, mul_zero, zero_add, exp2_one]
  exact (subM_eq_iff (show (1 : M) ≤ 2 by exact le_of_lt one_lt_two)).mpr
    (by norm_num)

theorem marked_succ (x : M) : marked (x + 1) = 4 * marked x + 3 := by
  apply (subM_eq_iff (one_le_exp2M (2 * (x + 1) + 1))).mpr
  have he : exp2 (2 * (x + 1) + 1) = 4 * exp2 (2 * x + 1) := by
    rw [show 2 * (x + 1) + 1 = (2 * x + 1) + 1 + 1 by ring,
      exp2_succ_eq_two_mul, exp2_succ_eq_two_mul]
    ring
  calc
    1 + (4 * marked x + 3) = 4 * (marked x + 1) := by ring
    _ = 4 * exp2 (2 * x + 1) := by
      rw [marked, subM_add_cancel (one_le_exp2M _)]
    _ = exp2 (2 * (x + 1) + 1) := he.symm

theorem marked_injective : Function.Injective (marked : M → M) := by
  intro x y h
  have he := congrArg (fun z : M ↦ z + 1) h
  simp only [marked, subM_add_cancel (one_le_exp2M _)] at he
  have hm := exp2_strictMono.injective he
  exact (mul_right_injective₀ (show (2 : M) ≠ 0 by exact ne_of_gt ExpArith.two_pos))
    (add_right_cancel hm)

theorem le_marked (x : M) : x ≤ marked x := by
  apply le_trans _ (le_subM_exp2 (2 * x + 1))
  rw [two_mul]
  exact le_self_add.trans le_self_add

theorem divM_four_zero : divM (0 : M) 4 = 0 :=
  (divM_eq_and_modM_eq (by simp : (0 : M) = 4 * 0 + 0)
    (by norm_num : (0 : M) < 4)).1

theorem modM_four_zero : modM (0 : M) 4 = 0 :=
  (divM_eq_and_modM_eq (by simp : (0 : M) = 4 * 0 + 0)
    (by norm_num : (0 : M) < 4)).2

theorem divM_four_one : divM (1 : M) 4 = 0 :=
  (divM_eq_and_modM_eq (by simp : (1 : M) = 4 * 0 + 1)
    (by norm_num : (1 : M) < 4)).1

theorem modM_four_one : modM (1 : M) 4 = 1 :=
  (divM_eq_and_modM_eq (by simp : (1 : M) = 4 * 0 + 1)
    (by norm_num : (1 : M) < 4)).2

theorem divM_four_three : divM (3 : M) 4 = 0 :=
  (divM_eq_and_modM_eq (by simp : (3 : M) = 4 * 0 + 3)
    (by norm_num : (3 : M) < 4)).1

theorem modM_four_three : modM (3 : M) 4 = 3 :=
  (divM_eq_and_modM_eq (by simp : (3 : M) = 4 * 0 + 3)
    (by norm_num : (3 : M) < 4)).2

theorem divM_marked_succ (x : M) : divM (marked (x + 1)) 4 = marked x :=
  (divM_eq_and_modM_eq (marked_succ x) (by norm_num : (3 : M) < 4)).1

theorem modM_marked_succ (x : M) : modM (marked (x + 1)) 4 = 3 :=
  (divM_eq_and_modM_eq (marked_succ x) (by norm_num : (3 : M) < 4)).2

@[simp] theorem read_unary (x : M) : (unary x).read = 0 := modM_four_zero

theorem act_increment (x : M) : (unary x).act 3 .right = unary (x + 1) := by
  apply Tape.ext <;> simp [Tape.act, unary, marked_succ, divM_four_zero]

theorem act_peek_zero : (unary (0 : M)).act 0 .left = ⟨0, 1⟩ := by
  apply Tape.ext <;> simp [Tape.act, unary, marked_zero, divM_four_zero,
    divM_four_one, modM_four_one]

theorem act_peek_succ (x : M) : (unary (x + 1)).act 0 .left = ⟨marked x, 3⟩ := by
  apply Tape.ext <;> simp [Tape.act, unary, divM_four_zero,
    divM_marked_succ, modM_marked_succ]

theorem act_peek_nonzero {x : M} (hx : x ≠ 0) :
    (unary x).act 0 .left = ⟨marked (subM x 1), 3⟩ := by
  have hone : (1 : M) ≤ x := by
    simpa only [zero_add] using add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm hx))
  have he : subM x 1 + 1 = x := subM_add_cancel hone
  conv_lhs => rw [← he]
  exact act_peek_succ _

theorem read_origin : (⟨0, 1⟩ : Tape M).read = 1 := modM_four_one

theorem read_tally (x : M) : (⟨x, 3⟩ : Tape M).read = 3 := modM_four_three

theorem act_restore_zero : (⟨0, 1⟩ : Tape M).act 1 .right = unary 0 := by
  apply Tape.ext <;> simp [Tape.act, unary, marked_zero, divM_four_one]

theorem act_remove_tally (x : M) : (⟨marked x, 3⟩ : Tape M).act 0 .stay = unary x := by
  apply Tape.ext <;> simp [Tape.act, unary, divM_four_three]

def Query (Z : Set M) (t : Tape M) : Prop :=
  ∃ x ≤ t.left, t = unary x ∧ x ∈ Z

@[simp] theorem query_unary_iff (Z : Set M) (x : M) : Query Z (unary x) ↔ x ∈ Z := by
  constructor
  · rintro ⟨y, _, h, hy⟩
    have hxy := marked_injective (congrArg Tape.left h)
    simpa only [hxy] using hy
  · exact fun hx ↦ ⟨x, le_marked x, rfl, hx⟩

theorem read_lt_four (hI0 : ModelsISigma 0 M ∅) (t : Tape M) : t.read < 4 :=
  modM_lt hI0 (by norm_num : (0 : M) < 4)

noncomputable def symbolOf (x : M) : Symbol := by
  classical
  exact if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else 3

private theorem exists_fin_value (k : ℕ) {x : M} (hx : x < (k : M)) :
    ∃ i : Fin k, (i.val : M) = x := by
  induction k with
  | zero => simp only [Nat.cast_zero, not_lt_zero] at hx
  | succ k ih =>
    rw [Nat.cast_add_one] at hx
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hx) with hlt | heq
    · obtain ⟨i, hi⟩ := ih hlt
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last k, heq.symm⟩

theorem symbolOf_value {x : M} (hx : x < 4) : ((symbolOf x).val : M) = x := by
  obtain ⟨i, rfl⟩ := exists_fin_value 4 hx
  fin_cases i <;> norm_num [symbolOf]

noncomputable def Tape.readSymbol (t : Tape M) : Symbol := symbolOf t.read

theorem Tape.readSymbol_value (hI0 : ModelsISigma 0 M ∅) (t : Tape M) :
    (t.readSymbol.val : M) = t.read := symbolOf_value (read_lt_four hI0 t)

@[simp] theorem readSymbol_unary (x : M) : (unary x).readSymbol = 0 := by
  simp [Tape.readSymbol, symbolOf]

theorem readSymbol_origin : (⟨0, 1⟩ : Tape M).readSymbol = 1 := by
  norm_num [Tape.readSymbol, read_origin, symbolOf]

theorem readSymbol_tally (x : M) : (⟨x, 3⟩ : Tape M).readSymbol = 3 := by
  norm_num [Tape.readSymbol, read_tally, symbolOf]

namespace Syntax

noncomputable def marked {r : ℕ} (X : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r :=
  (((UniformBoundedFunction.const 2).mul X).add (.const 1)).exp2.subM (.const 1)

@[simp] theorem eval_marked {r : ℕ} (X : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (marked X).eval v = OracleMultitape.marked (X.eval v) := by
  simp [marked, OracleMultitape.marked]

noncomputable def queryPredicate : UniformOraclePredicate.{u} 2 :=
  let body : UniformOraclePredicate.{u} 3 :=
    (UniformOraclePredicate.arithmetic (.eq (.var 0) (marked (.var 2)))).and
      ((UniformOraclePredicate.arithmetic (.eq (.var 1) (.const 0))).and (.oracleMem (.var 2)))
  body.exBound ((UniformBoundedFunction.var 0).add (.const 1))

@[simp] theorem eval_queryPredicate (Z : Set M) (v : Fin 2 → M) :
    queryPredicate.eval Z v ↔ Query Z (⟨v 0, v 1⟩ : Tape M) := by
  simp only [queryPredicate, UniformOraclePredicate.eval_exBound,
    UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_const, Nat.cast_one, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.arithmetic, UniformBoundedPredicate.eval_eq,
    eval_marked, UniformOraclePredicate.eval_oracleMem, Nat.cast_zero]
  change (∃ x < v 0 + 1, v 0 = OracleMultitape.marked x ∧ v 1 = 0 ∧ x ∈ Z) ↔ _
  simp only [lt_add_one_iff, Query, unary, Tape.mk.injEq, and_assoc]

noncomputable def query {r : ℕ} (L R : UniformBoundedFunction.{u} r) :
    UniformOraclePredicate.{u} r := queryPredicate.comp ![L, R]

@[simp] theorem eval_query {r : ℕ} (L R : UniformBoundedFunction.{u} r)
    (Z : Set M) (v : Fin r → M) :
    (query L R).eval Z v ↔ Query Z (⟨L.eval v, R.eval v⟩ : Tape M) := by
  simp [query]

end Syntax

end Pigeonhole_Principle.OracleMultitape
