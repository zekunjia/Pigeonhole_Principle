module

public import Pigeonhole_Principle.UniformPiPredicates
public import Pigeonhole_Principle.PrenexClosure

@[expose] public section

namespace Pigeonhole_Principle.UniformPiPredicate

universe u

noncomputable def and {n r : ℕ} (P Q : UniformPiPredicate.{u} n r) :
    UniformPiPredicate.{u} n r := by
  let he := exists_isPi_and.{u} P.isPi Q.isPi
  exact ⟨fun v ↦ P.eval v ∧ Q.eval v, he.choose, he.choose_spec.1,
    fun {M} _ hI v ↦ (he.choose_spec.2 M v (emptySetAssignment M)).trans
      (and_congr (P.holds_iff hI v) (Q.holds_iff hI v))⟩

noncomputable def andBounded {n r : ℕ} (P : UniformPiPredicate.{u} n r)
    (Q : UniformBoundedPredicate.{u} r) : UniformPiPredicate.{u} n r := by
  let he := exists_isPi_and_sigma0.{u} P.isPi Q.formula Q.delta0
  exact ⟨fun v ↦ P.eval v ∧ Q.eval v, he.choose, he.choose_spec.1,
    fun {M} _ hI v ↦ (he.choose_spec.2 M v (emptySetAssignment M)).trans
      (and_congr (P.holds_iff hI v)
        (Q.holds_iff ((modelsFirstOrderISigma_iff 0 M).mp hI.zero) v))⟩

noncomputable def guarded {n r : ℕ} (P : UniformPiPredicate.{u} n r)
    (Q : UniformBoundedPredicate.{u} r) : UniformPiPredicate.{u} n r := P.imp0 Q

variable {M : Type u} [ExpArith M] {n r : ℕ}

@[simp] theorem eval_and (P Q : UniformPiPredicate.{u} n r) (v : Fin r → M) :
    (P.and Q).eval v ↔ P.eval v ∧ Q.eval v := Iff.rfl

@[simp] theorem eval_andBounded (P : UniformPiPredicate.{u} n r)
    (Q : UniformBoundedPredicate.{u} r) (v : Fin r → M) :
    (P.andBounded Q).eval v ↔ P.eval v ∧ Q.eval v := Iff.rfl

@[simp] theorem eval_guarded (P : UniformPiPredicate.{u} n r)
    (Q : UniformBoundedPredicate.{u} r) (v : Fin r → M) :
    (P.guarded Q).eval v ↔ Q.eval v → P.eval v := Iff.rfl

end Pigeonhole_Principle.UniformPiPredicate
