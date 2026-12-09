module

public import Pigeonhole_Principle.OracleDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def OracleSetJoin (A B : Set M) : Set M :=
  {x | (modM x 2 = 0 ∧ divM x 2 ∈ A) ∨
    (modM x 2 = 1 ∧ divM x 2 ∈ B)}

def OracleEven (R : Set M) : Set M := {x | 2 * x ∈ R}

def OracleOdd (R : Set M) : Set M := {x | 2 * x + 1 ∈ R}

@[simp] theorem oracleSetJoin_even (A B : Set M) (x : M) :
    2 * x ∈ OracleSetJoin A B ↔ x ∈ A := by
  have hd := divM_eq_and_modM_eq (q := x) (r := 0)
    (a := 2 * x) (b := 2) (by simp) ExpArith.two_pos
  simp only [OracleSetJoin, Set.mem_ofPred_eq, hd.1, hd.2,
    zero_ne_one, false_and, or_false, true_and]

@[simp] theorem oracleSetJoin_odd (A B : Set M) (x : M) :
    2 * x + 1 ∈ OracleSetJoin A B ↔ x ∈ B := by
  have h12 : (1 : M) < 2 := by simpa only [one_add_one_eq_two] using ExpArith.lt_add_one (1 : M)
  have hd := divM_eq_and_modM_eq (q := x) (r := 1)
    (a := 2 * x + 1) (b := 2) rfl h12
  simp only [OracleSetJoin, Set.mem_ofPred_eq, hd.1, hd.2,
    one_ne_zero, false_and, false_or, true_and]

@[simp] theorem oracleEven_join (A B : Set M) :
    OracleEven (OracleSetJoin A B) = A := by
  ext x
  exact oracleSetJoin_even A B x

@[simp] theorem oracleOdd_join (A B : Set M) :
    OracleOdd (OracleSetJoin A B) = B := by
  ext x
  exact oracleSetJoin_odd A B x

theorem oracleSetJoin_columns (hI0 : ModelsISigma 0 M ∅) (R : Set M) :
    OracleSetJoin (OracleEven R) (OracleOdd R) = R := by
  ext x
  have hm : modM x 2 ≤ 1 := by
    apply lt_add_one_iff.mp
    simpa only [one_add_one_eq_two] using modM_lt hI0 (a := x) ExpArith.two_pos
  have hd := mul_divM_add_modM hI0 (a := x) ExpArith.two_pos
  rcases lt_or_eq_of_le hm with hm | hm
  · have h0 : modM x 2 = 0 := le_antisymm (lt_add_one_iff.mp (by simpa only [zero_add] using hm)) zero_le
    simp only [h0, add_zero] at hd
    simp only [OracleSetJoin, OracleEven, OracleOdd, Set.mem_ofPred_eq,
      h0, zero_ne_one, false_and, or_false, true_and, hd]
  · simp only [hm] at hd
    simp only [OracleSetJoin, OracleEven, OracleOdd, Set.mem_ofPred_eq,
      hm, one_ne_zero, false_and, false_or, true_and, hd]

end Pigeonhole_Principle
