module

public import Pigeonhole_Principle.UniformBoundedChoice
public import Pigeonhole_Principle.WeightAveragingDivision

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem modM_zero_right {M : Type u} [ExpArith M] (a : M) : modM a 0 = a := by
  classical
  rw [modM_def]
  have hn : ¬ ∃ q r : M, a = 0 * q + r ∧ r < 0 := by
    rintro ⟨_, r, _, hr⟩
    exact not_lt_of_ge (zero_le : (0 : M) ≤ r) hr
  simp only [hn, dite_false]

theorem modM_eq_subM {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (a b : M) : modM a b = subM a (b * divM a b) := by
  rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ b) with hb | hb
  · rw [← hb, modM_zero_right, zero_mul, subM_zero]
  · have h := mul_divM_add_modM hI0 (a := a) hb
    have hle : b * divM a b ≤ a := le_trans le_self_add h.le
    exact ((subM_eq_iff hle).mpr h).symm

namespace UniformBoundedFunction

noncomputable def divBase : UniformBoundedFunction.{u} 2 where
  eval := fun v ↦ ExpArith.divM (v 0) (v 1)
  graph := .or
    (.and (.eq (.var 1) .zero) (.eq (.var 2) .zero))
    (.bdExLe (.var 0)
      (.and (.eq (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
        (.lt (.var 3) (.var 1))))
  graph_delta0 := .or (.and (.eq _ _) (.eq _ _))
    (.bdExLe _ (.and (.eq _ _) (.lt _ _)))
  bound := .add (.var 0) .one
  graph_iff := by
    intro M _ hI0 v y
    simp only [FOHolds, L2Formula.holds_or, L2Formula.holds_and,
      L2Formula.holds_bdExLe, L2Formula.holds_eq, L2Formula.holds_lt,
      L2Term.eval_var, L2Term.eval_zero, L2Term.eval_add, L2Term.eval_mul]
    change ((v 1 = 0 ∧ y = 0) ∨
      ∃ z ≤ v 0, v 0 = v 1 * y + z ∧ z < v 1) ↔ ExpArith.divM (v 0) (v 1) = y
    constructor
    · rintro (⟨hb, hy⟩ | ⟨z, _, h, hz⟩)
      · rw [hb, hy, divM_zero_right]
      · exact (divM_eq_and_modM_eq h hz).1
    · intro hy
      rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ v 1) with hb | hb
      · exact Or.inl ⟨hb.symm, by simpa only [← hb, divM_zero_right] using hy.symm⟩
      · have h := mul_divM_add_modM hI0 (a := v 0) hb
        refine Or.inr ⟨modM (v 0) (v 1), le_trans le_add_self h.le, ?_, modM_lt hI0 hb⟩
        simpa only [hy] using h.symm
  lt_bound := by
    intro M _ hI0 v
    exact lt_of_le_of_lt (divM_le_left hI0 _ _) (ExpArith.lt_add_one _)

noncomputable def divM {r : ℕ} (F G : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := divBase.comp ![F, G]

noncomputable def modM {r : ℕ} (F G : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := F.subM (G.mul (F.divM G))

@[simp] theorem eval_divM {M : Type u} [ExpArith M] {r : ℕ}
    (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (F.divM G).eval v = ExpArith.divM (F.eval v) (G.eval v) := rfl

theorem eval_modM {M : Type u} [ExpArith M] {r : ℕ} (hI0 : ModelsISigma 0 M ∅)
    (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (F.modM G).eval v = ExpArith.modM (F.eval v) (G.eval v) :=
  (modM_eq_subM hI0 _ _).symm

end UniformBoundedFunction
end Pigeonhole_Principle
