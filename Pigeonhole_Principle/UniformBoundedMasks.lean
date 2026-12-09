module

public import Pigeonhole_Principle.UniformBoundedConditional

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem UniformBoundedPredicate.exists_mask {r : ℕ}
    (P : UniformBoundedPredicate.{u} (r + 1)) (B : UniformBoundedFunction.{u} r) :
    ∃ F : UniformBoundedFunction.{u} r,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
        F.eval v < exp2 (B.eval v) ∧
        ∀ x < B.eval v, bitM (F.eval v) x = 1 ↔ P.eval (Fin.snoc v x) := by
  let G : UniformBoundedFunction.{u} (r + 1) := .ite P (.const 1) (.const 0)
  have hb : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin r → M) x, x < B.eval v →
      G.eval (Fin.snoc v x) < exp2 ((UniformBoundedFunction.const 1).eval v) := by
    intro M _ _hI0 v x _hx
    classical
    by_cases hp : P.eval (Fin.snoc v x) <;> simp [G, hp, exp2_one]
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_tabulation G (.const 1) B hb
  refine ⟨F, fun {M} _ hI0 v ↦ ?_⟩
  obtain ⟨hbound, hbits⟩ := hF hI0 v
  refine ⟨by simpa using hbound, fun x hx ↦ ?_⟩
  have hs := hbits x hx
  simp only [UniformBoundedFunction.eval_const, Nat.cast_one] at hs
  rw [bitM_eq_seqAt_one, hs]
  classical
  by_cases hp : P.eval (Fin.snoc v x) <;> simp [G, hp]

namespace UniformBoundedFunction

theorem exists_rowTabulation {r : ℕ} (F : UniformBoundedFunction.{u} (r + 1))
    (K A : UniformBoundedFunction.{u} r)
    (hbound : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin r → M) x, x < A.eval v →
      F.eval (Fin.snoc v x) < ExpArith.exp2 (K.eval v)) :
    ∃ G : UniformBoundedFunction.{u} r,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
        ∀ x < A.eval v, Pigeonhole_Principle.rowAt (G.eval v) x = F.eval (Fin.snoc v x) := by
  obtain ⟨C, hC⟩ := exists_tabulation F K A hbound
  refine ⟨K.pair C, fun {M} _ hI0 v x hx ↦ ?_⟩
  change Pigeonhole_Principle.rowAt (mPair (K.eval v) (C.eval v)) x = _
  rw [rowAt_pair hI0]
  exact (hC hI0 v).2 x hx

end UniformBoundedFunction

end Pigeonhole_Principle
