module

public import Pigeonhole_Principle.UniformBoundedPredicates

@[expose] public section

namespace Pigeonhole_Principle.UniformBoundedFunction

open ExpArith

universe u

noncomputable def subBase : UniformBoundedFunction.{u} 2 where
  eval := fun v ↦ subM (v 0) (v 1)
  graph := .or
    (.and (.le (.var 1) (.var 0)) (.eq (.add (.var 1) (.var 2)) (.var 0)))
    (.and (.lt (.var 0) (.var 1)) (.eq (.var 2) .zero))
  graph_delta0 := .or (.and (.le _ _) (.eq _ _)) (.and (.lt _ _) (.eq _ _))
  bound := .add (.var 0) .one
  graph_iff := by
    intro M _ _hI0 v y
    simp only [FOHolds, L2Formula.holds_or, L2Formula.holds_and]
    change ((v 1 ≤ v 0 ∧ v 1 + y = v 0) ∨ (¬v 1 ≤ v 0 ∧ y = 0)) ↔
      subM (v 0) (v 1) = y
    by_cases h : v 1 ≤ v 0
    · simp [h, subM_eq_iff h]
    · simp [h, subM_eq_zero_of_le (le_of_not_ge h), eq_comm]
  lt_bound := by
    intro M _ _hI0 v
    exact lt_of_le_of_lt (subM_le _ _) (ExpArith.lt_add_one _)

noncomputable def subM {r : ℕ} (F G : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := subBase.comp ![F, G]

@[simp] theorem eval_subM {M : Type u} [ExpArith M] {r : ℕ}
    (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (F.subM G).eval v = ExpArith.subM (F.eval v) (G.eval v) := rfl

noncomputable def of_unique {r : ℕ} (P : UniformBoundedPredicate.{u} (r + 1))
    (B : L2Term r)
    (hex : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
      ∃! y, y < B.eval v ∧ P.eval (Fin.snoc v y)) : UniformBoundedFunction.{u} r := by
  classical
  let f : {M : Type u} → [ExpArith M] → (Fin r → M) → M :=
    fun {M} _ v ↦ if h : ∃ y, y < B.eval v ∧ P.eval (Fin.snoc v y) then h.choose else 0
  let G : UniformBoundedPredicate.{u} (r + 1) :=
    (UniformBoundedPredicate.lt (.var (Fin.last r)) (.term B.lift)).and P
  refine {
    eval := f
    graph := G.formula
    graph_delta0 := G.delta0
    bound := B
    graph_iff := ?_
    lt_bound := ?_ }
  · intro M _ hI0 v y
    rw [G.holds_iff hI0]
    have hG : G.eval (Fin.snoc v y) ↔ y < B.eval v ∧ P.eval (Fin.snoc v y) := by
      simp [G]
    rw [hG]
    obtain ⟨z, hz, hu⟩ := hex hI0 v
    have he : ∃ y, y < B.eval v ∧ P.eval (Fin.snoc v y) := ⟨z, hz⟩
    have hf : f v < B.eval v ∧ P.eval (Fin.snoc v (f v)) := by
      simpa [f, he] using he.choose_spec
    exact ⟨fun hy ↦ (hu _ hf).trans (hu _ hy).symm, fun hy ↦ hy ▸ hf⟩
  · intro M _ hI0 v
    have he := (hex hI0 v).exists
    simpa [f, he] using he.choose_spec.1

theorem of_unique_spec {M : Type u} [ExpArith M] {r : ℕ}
    (P : UniformBoundedPredicate.{u} (r + 1)) (B : L2Term r)
    (hex : ∀ {N : Type u} [ExpArith N] (_hI0 : ModelsISigma 0 N ∅) (v : Fin r → N),
      ∃! y, y < B.eval v ∧ P.eval (Fin.snoc v y))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin r → M) :
    P.eval (Fin.snoc v ((of_unique P B hex).eval v)) := by
  have hh := (of_unique P B hex).graph_iff hI0 v ((of_unique P B hex).eval v)
  have ht := hh.mpr rfl
  change FOHolds
    ((UniformBoundedPredicate.lt (.var (Fin.last r)) (.term B.lift)).and P).formula _ at ht
  rw [((UniformBoundedPredicate.lt (.var (Fin.last r)) (.term B.lift)).and P).holds_iff hI0] at ht
  exact ht.2

end Pigeonhole_Principle.UniformBoundedFunction
