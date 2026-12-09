module

public import Pigeonhole_Principle.UniformBoundedPrimitives

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

structure UniformBoundedPredicate (r : ℕ) where
  eval : {M : Type u} → [ExpArith M] → (Fin r → M) → Prop
  formula : FOFormula r
  delta0 : formula.IsSigma0
  holds_iff : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
    (v : Fin r → M), FOHolds formula v ↔ eval v

namespace UniformBoundedPredicate

def of_formula {r : ℕ} (φ : FOFormula r) (hφ : φ.IsSigma0) :
    UniformBoundedPredicate.{u} r := ⟨fun v ↦ FOHolds φ v, φ, hφ, fun _ _ ↦ Iff.rfl⟩

def and {r : ℕ} (P Q : UniformBoundedPredicate.{u} r) : UniformBoundedPredicate.{u} r where
  eval := fun v ↦ P.eval v ∧ Q.eval v
  formula := .and P.formula Q.formula
  delta0 := .and P.delta0 Q.delta0
  holds_iff := by
    intro M _ hI0 v
    simp only [FOHolds, L2Formula.holds_and]
    exact and_congr (P.holds_iff hI0 v) (Q.holds_iff hI0 v)

def not {r : ℕ} (P : UniformBoundedPredicate.{u} r) : UniformBoundedPredicate.{u} r where
  eval := fun v ↦ ¬ P.eval v
  formula := .not P.formula
  delta0 := .not P.delta0
  holds_iff := by intro M _ hI0 v; exact not_congr (P.holds_iff hI0 v)

def imp {r : ℕ} (P Q : UniformBoundedPredicate.{u} r) : UniformBoundedPredicate.{u} r where
  eval := fun v ↦ P.eval v → Q.eval v
  formula := .imp P.formula Q.formula
  delta0 := .imp P.delta0 Q.delta0
  holds_iff := by intro M _ hI0 v; exact imp_congr (P.holds_iff hI0 v) (Q.holds_iff hI0 v)

def or {r : ℕ} (P Q : UniformBoundedPredicate.{u} r) : UniformBoundedPredicate.{u} r where
  eval := fun v ↦ P.eval v ∨ Q.eval v
  formula := .or P.formula Q.formula
  delta0 := .or P.delta0 Q.delta0
  holds_iff := by
    intro M _ hI0 v
    simp only [FOHolds, L2Formula.holds_or]
    exact or_congr (P.holds_iff hI0 v) (Q.holds_iff hI0 v)

def comp {r p : ℕ} (P : UniformBoundedPredicate.{u} r)
    (G : Fin r → UniformBoundedFunction.{u} p) : UniformBoundedPredicate.{u} p := by
  let B : L2Term p := UniformBounded.termSum (fun i ↦ (G i).bound)
  let ρG (i : Fin r) : Fin (p + 1) → Fin (p + r) :=
    Fin.snoc (fun j ↦ Fin.castAdd r j) (Fin.natAdd p i)
  let ψ : FOFormula (p + r) := .and (P.formula.renameVars (Fin.natAdd p))
    (UniformBounded.conjoin (fun i ↦ (G i).graph.renameVars (ρG i)))
  refine {
    eval := fun v ↦ P.eval (fun i ↦ (G i).eval v)
    formula := UniformBounded.boundedExs r B ψ
    delta0 := UniformBounded.boundedExs_isSigma0 _ _
      (.and (P.delta0.renameVars _) (UniformBounded.conjoin_isSigma0 _
        (fun i ↦ (G i).graph_delta0.renameVars _)))
    holds_iff := ?_ }
  intro M _ hI0 v
  rw [UniformBounded.holds_boundedExs]
  have henvP (w : Fin r → M) : Fin.append v w ∘ Fin.natAdd p = w := by ext i; simp
  have henvG (w : Fin r → M) (i : Fin r) :
      Fin.append v w ∘ ρG i = Fin.snoc v (w i) := by
    ext j
    cases j using Fin.lastCases <;> simp [ρG]
  have hψ (w : Fin r → M) : FOHolds ψ (Fin.append v w) ↔
      P.eval w ∧ ∀ i, (G i).eval v = w i := by
    simp only [ψ, FOHolds, L2Formula.holds_and, L2Formula.holds_renameVars, henvP]
    change (FOHolds P.formula w ∧ FOHolds
      (UniformBounded.conjoin (fun i ↦ (G i).graph.renameVars (ρG i))) _) ↔ _
    rw [P.holds_iff hI0, UniformBounded.holds_conjoin]
    simp only [FOHolds, L2Formula.holds_renameVars, henvG]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ (G i).graph_iff hI0 v (w i)
  simp_rw [hψ]
  constructor
  · rintro ⟨w, _hb, hp, hg⟩
    have hw : (fun i ↦ (G i).eval v) = w := funext hg
    rwa [hw]
  · intro hp
    refine ⟨fun i ↦ (G i).eval v, fun i ↦ ?_, hp, fun _ ↦ rfl⟩
    change (G i).eval v < (UniformBounded.termSum (fun j ↦ (G j).bound)).eval v
    rw [UniformBounded.eval_termSum]
    exact lt_of_lt_of_le ((G i).lt_bound hI0 v)
      (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : M) ≤ (G j).bound.eval v))
        (Finset.mem_univ i))

def eq {r : ℕ} (F G : UniformBoundedFunction.{u} r) : UniformBoundedPredicate.{u} r :=
  (of_formula (.eq (.var 0) (.var 1)) (.eq _ _)).comp ![F, G]

def le {r : ℕ} (F G : UniformBoundedFunction.{u} r) : UniformBoundedPredicate.{u} r :=
  (of_formula (.le (.var 0) (.var 1)) (.le _ _)).comp ![F, G]

def lt {r : ℕ} (F G : UniformBoundedFunction.{u} r) : UniformBoundedPredicate.{u} r :=
  (of_formula (.lt (.var 0) (.var 1)) (.lt _ _)).comp ![F, G]

def allBound {r : ℕ} (P : UniformBoundedPredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) : UniformBoundedPredicate.{u} r := by
  let B' := B.comp (fun i ↦ UniformBoundedFunction.var i.castSucc)
  let G := (lt (UniformBoundedFunction.var (Fin.last r)) B').imp P
  refine {
    eval := fun v ↦ ∀ x < B.eval v, P.eval (Fin.snoc v x)
    formula := .bdAllLt B.bound G.formula
    delta0 := .bdAllLt _ G.delta0
    holds_iff := ?_ }
  intro M _ hI0 v
  rw [FOHolds, L2Formula.holds_bdAllLt]
  change (∀ x < B.bound.eval v, FOHolds G.formula (Fin.snoc v x)) ↔ _
  have hg (x : M) : G.eval (Fin.snoc v x) ↔
      x < B.eval v → P.eval (Fin.snoc v x) := by
    dsimp only [G, imp]
    apply imp_congr _ Iff.rfl
    have hlt : (lt (UniformBoundedFunction.var (Fin.last r)) B').eval (Fin.snoc v x) ↔
        (UniformBoundedFunction.var (Fin.last r)).eval (Fin.snoc v x) < B'.eval (Fin.snoc v x) := not_le
    simpa only [UniformBoundedFunction.eval_var, B', UniformBoundedFunction.eval_comp,
      Fin.snoc_last, Fin.snoc_castSucc] using hlt
  simp_rw [G.holds_iff hI0, hg]
  exact ⟨fun h x hx ↦ h x (lt_trans hx (B.lt_bound hI0 v)) hx,
    fun h x _hx hxb ↦ h x hxb⟩

def exBound {r : ℕ} (P : UniformBoundedPredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) : UniformBoundedPredicate.{u} r :=
  (P.not.allBound B).not

variable {M : Type u} [ExpArith M] {r : ℕ}

@[simp] theorem eval_and (P Q : UniformBoundedPredicate.{u} r) (v : Fin r → M) :
    (P.and Q).eval v ↔ P.eval v ∧ Q.eval v := Iff.rfl
@[simp] theorem eval_not (P : UniformBoundedPredicate.{u} r) (v : Fin r → M) :
    P.not.eval v ↔ ¬ P.eval v := Iff.rfl
@[simp] theorem eval_imp (P Q : UniformBoundedPredicate.{u} r) (v : Fin r → M) :
    (P.imp Q).eval v ↔ P.eval v → Q.eval v := Iff.rfl
@[simp] theorem eval_or (P Q : UniformBoundedPredicate.{u} r) (v : Fin r → M) :
    (P.or Q).eval v ↔ P.eval v ∨ Q.eval v := Iff.rfl
@[simp] theorem eval_eq (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (eq F G).eval v ↔ F.eval v = G.eval v := Iff.rfl
@[simp] theorem eval_le (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (le F G).eval v ↔ F.eval v ≤ G.eval v := Iff.rfl
@[simp] theorem eval_lt (F G : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (lt F G).eval v ↔ F.eval v < G.eval v := not_le
@[simp] theorem eval_allBound (P : UniformBoundedPredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (P.allBound B).eval v ↔ ∀ x < B.eval v, P.eval (Fin.snoc v x) := Iff.rfl
@[simp] theorem eval_exBound (P : UniformBoundedPredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (P.exBound B).eval v ↔ ∃ x < B.eval v, P.eval (Fin.snoc v x) := by
  simp only [exBound, eval_not, eval_allBound, not_forall, not_not, exists_prop]

@[simp] theorem eval_comp {q : ℕ} (P : UniformBoundedPredicate.{u} q)
    (F : Fin q → UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (P.comp F).eval v ↔ P.eval (fun i ↦ (F i).eval v) := Iff.rfl

end UniformBoundedPredicate

end Pigeonhole_Principle
