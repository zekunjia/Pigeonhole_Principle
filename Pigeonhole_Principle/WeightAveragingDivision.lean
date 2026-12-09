module

public import Pigeonhole_Principle.InternalSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem divM_zero_right (a : M) : divM a (0 : M) = 0 := by
  classical
  rw [divM_def]
  have hn : ¬ ∃ q r : M, a = 0 * q + r ∧ r < 0 := by
    rintro ⟨_, r, _, hr⟩
    exact not_lt_of_ge (zero_le : (0 : M) ≤ r) hr
  simp only [hn, dite_false]

theorem divM_le_left (hI0 : ModelsISigma 0 M ∅) (a b : M) : divM a b ≤ a := by
  rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ b) with hb | hb
  · rw [← hb, divM_zero_right]; exact zero_le
  · exact divM_le hI0 hb

theorem Delta0Function.divM (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ ExpArith.divM (v 0) (v 1)) := by
  have hr : Delta0Definable (fun v : Fin 4 → M ↦
      v 0 = v 1 * v 2 + v 3 ∧ v 3 < v 1) :=
    ((Delta0Function.var 0).eq (((Delta0Function.var 1).mul (.var 2)).add (.var 3))).and
      ((Delta0Function.var 3).lt (.var 1))
  have hex := hr.bounded_ex ((TermDefinable.var 0).add (.const 1))
  have hz : Delta0Definable (fun v : Fin 3 → M ↦ v 1 = 0 ∧ v 2 = 0) :=
    ((Delta0Function.var 1).eq (.const 0)).and ((Delta0Function.var 2).eq (.const 0))
  have hgraph : Delta0Definable (fun v : Fin 3 → M ↦
      ExpArith.divM (v 0) (v 1) = v 2) := by
    refine (hz.or hex).congr (fun v ↦ ?_)
    constructor
    · rintro (⟨hb, hq⟩ | ⟨r, _, heq, hrb⟩)
      · rw [hb, divM_zero_right, hq]
      · exact (divM_eq_and_modM_eq heq hrb).1
    · intro hq
      rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ v 1) with hb | hb
      · exact Or.inl ⟨hb.symm, by simpa only [← hb, divM_zero_right] using hq.symm⟩
      · have heq := mul_divM_add_modM hI0 (a := v 0) hb
        have hrem : modM (v 0) (v 1) ≤ v 0 := by
          exact le_trans (show modM (v 0) (v 1) ≤
            v 1 * ExpArith.divM (v 0) (v 1) + modM (v 0) (v 1) from le_add_self) heq.le
        exact Or.inr ⟨modM (v 0) (v 1), lt_add_one_iff.mpr hrem,
          by change v 0 = v 1 * v 2 + modM (v 0) (v 1)
             simpa only [hq] using heq.symm, modM_lt hI0 hb⟩
  exact ⟨hgraph, fun v ↦ v 0 + 1, (TermDefinable.var 0).add (.const 1),
    fun v ↦ lt_of_le_of_lt (divM_le_left hI0 _ _) (ExpArith.lt_add_one _)⟩

theorem Delta0Function.quotient {n : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {f g : (Fin n → M) → M} (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ ExpArith.divM (f v) (g v)) :=
  (Delta0Function.divM hI0).binary_comp hf hg

theorem rounded_normalizer_bounds (hI0 : ModelsISigma 0 M ∅)
    {P N : M} (hN : 0 < N) (hNP : N ≤ P) :
    P ≤ (1 + divM P N) * N ∧ (1 + divM P N) * N ≤ 2 * P := by
  have hdiv := mul_divM_add_modM hI0 (a := P) hN
  have hmod := modM_lt hI0 (a := P) hN
  constructor
  · exact le_of_lt (calc
      P = N * divM P N + modM P N := hdiv.symm
      _ < N * divM P N + N := add_lt_add_of_le_of_lt le_rfl hmod
      _ = (1 + divM P N) * N := by rw [add_mul, one_mul]; ac_rfl)
  · have hq : N * divM P N ≤ P := by
      exact le_trans (show N * divM P N ≤ N * divM P N + modM P N from le_self_add) hdiv.le
    calc
      (1 + divM P N) * N = N + N * divM P N := by rw [add_mul, one_mul, mul_comm]
      _ ≤ P + P := add_le_add hNP hq
      _ = 2 * P := (two_mul P).symm

end Pigeonhole_Principle
