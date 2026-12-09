module

public import Pigeonhole_Principle.UniformBoundedHigher
public import Pigeonhole_Principle.UniformBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

universe u

structure UniformPiPredicate (n r : ℕ) where
  eval : {M : Type u} → [ExpArith M] → (Fin r → M) → Prop
  formula : FOFormula r
  isPi : formula.IsPi n
  holds_iff : ∀ {M : Type u} [ExpArith M] (_hI : ModelsFirstOrderISigma n M)
    (v : Fin r → M), FOHolds formula v ↔ eval v

namespace UniformPiPredicate

def of_formula {n r : ℕ} (φ : FOFormula r) (hφ : φ.IsPi n) :
    UniformPiPredicate.{u} n r := ⟨fun v ↦ FOHolds φ v, φ, hφ, fun _ _ ↦ Iff.rfl⟩

noncomputable def comp {n r p : ℕ} (P : UniformPiPredicate.{u} n r)
    (F : Fin r → UniformBoundedFunction.{u} p) : UniformPiPredicate.{u} n p := by
  let ex := exists_uniform_pi_function_comp.{u} P.formula P.isPi F
  exact {
    eval := fun v ↦ P.eval (fun i ↦ (F i).eval v)
    formula := ex.choose
    isPi := ex.choose_spec.1
    holds_iff := fun hI v ↦ (ex.choose_spec.2 _
      ((modelsFirstOrderISigma_iff 0 _).mp hI.zero) v).trans (P.holds_iff hI _)
  }

def rename {n r p : ℕ} (P : UniformPiPredicate.{u} n r) (f : Fin r → Fin p) :
    UniformPiPredicate.{u} n p where
  eval := fun v ↦ P.eval (v ∘ f)
  formula := P.formula.renameVars f
  isPi := P.isPi.renameVars f
  holds_iff := by
    intro M _ hI v
    exact (L2Formula.holds_renameVars _ _ _ _).trans (P.holds_iff hI _)

noncomputable def imp0 {n r : ℕ} (P : UniformPiPredicate.{u} n r)
    (Q : UniformBoundedPredicate.{u} r) : UniformPiPredicate.{u} n r := by
  let ex := exists_isPi_imp_sigma0.{u} P.isPi Q.formula Q.delta0
  exact {
    eval := fun v ↦ Q.eval v → P.eval v
    formula := ex.choose
    isPi := ex.choose_spec.1
    holds_iff := fun hI v ↦ (ex.choose_spec.2 _ v (emptySetAssignment _)).trans
      (imp_congr (Q.holds_iff ((modelsFirstOrderISigma_iff 0 _).mp hI.zero) v)
        (P.holds_iff hI v))
  }

noncomputable def allBound {n r : ℕ} (P : UniformPiPredicate.{u} n (r + 1))
    (B : L2Term r) : UniformPiPredicate.{u} n r := by
  let ex := exists_uniform_isPi_boundedAll_lt.{u} B P.isPi
  exact {
    eval := fun v ↦ ∀ x < B.eval v, P.eval (Fin.snoc v x)
    formula := ex.choose
    isPi := ex.choose_spec.1
    holds_iff := fun hI v ↦ (ex.choose_spec.2 _ v (emptySetAssignment _)).trans
      (forall_congr' fun x ↦ imp_congr_right fun _ ↦ P.holds_iff hI _)
  }

noncomputable def exBound {n r : ℕ} (P : UniformPiPredicate.{u} n (r + 1))
    (B : L2Term r) : UniformPiPredicate.{u} n r := by
  let ex := exists_uniform_isPi_boundedEx_lt.{u} B P.isPi
  exact {
    eval := fun v ↦ ∃ x < B.eval v, P.eval (Fin.snoc v x)
    formula := ex.choose
    isPi := ex.choose_spec.1
    holds_iff := fun hI v ↦ (ex.choose_spec.2 _ hI v).trans
      (exists_congr fun x ↦ and_congr_right fun _ ↦ P.holds_iff hI _)
  }

variable {M : Type u} [ExpArith M] {n r : ℕ}

@[simp] theorem eval_of_formula (φ : FOFormula r) (hφ : φ.IsPi n) (v : Fin r → M) :
    (of_formula.{u} φ hφ).eval v ↔ FOHolds φ v := Iff.rfl
@[simp] theorem eval_comp {p : ℕ} (P : UniformPiPredicate.{u} n p)
    (F : Fin p → UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (P.comp F).eval v ↔ P.eval (fun i ↦ (F i).eval v) := Iff.rfl
@[simp] theorem eval_rename {p : ℕ} (P : UniformPiPredicate.{u} n p)
    (f : Fin p → Fin r) (v : Fin r → M) :
    (P.rename f).eval v ↔ P.eval (v ∘ f) := Iff.rfl
@[simp] theorem eval_imp0 (P : UniformPiPredicate.{u} n r)
    (Q : UniformBoundedPredicate.{u} r) (v : Fin r → M) :
    (P.imp0 Q).eval v ↔ Q.eval v → P.eval v := Iff.rfl
@[simp] theorem eval_allBound (P : UniformPiPredicate.{u} n (r + 1))
    (B : L2Term r) (v : Fin r → M) :
    (P.allBound B).eval v ↔ ∀ x < B.eval v, P.eval (Fin.snoc v x) := Iff.rfl
@[simp] theorem eval_exBound (P : UniformPiPredicate.{u} n (r + 1))
    (B : L2Term r) (v : Fin r → M) :
    (P.exBound B).eval v ↔ ∃ x < B.eval v, P.eval (Fin.snoc v x) := Iff.rfl

end UniformPiPredicate

end Pigeonhole_Principle
