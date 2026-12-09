module

public import Pigeonhole_Principle.ProofSoundness
public import Pigeonhole_Principle.UniformBoundedPredicates

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

def allVariables : {m : ℕ} → FOFormula m → FOFormula 0
  | 0, φ => φ
  | _ + 1, φ => allVariables (.all φ)

theorem holds_allVariables {M : Type*} [ExpArith M] {m : ℕ} (φ : FOFormula m) :
    FOHolds (allVariables φ) (Fin.elim0 : Fin 0 → M) ↔
      ∀ v : Fin m → M, FOHolds φ v := by
  induction m with
  | zero =>
      change FOHolds φ (Fin.elim0 : Fin 0 → M) ↔ _
      constructor
      · intro h v
        have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        simpa only [hv] using h
      · intro h
        exact h Fin.elim0
  | succ m ih =>
      rw [allVariables, ih]
      constructor
      · intro h v
        simpa only [Fin.snoc_init_self] using h (Fin.init v) (v (Fin.last m))
      · intro h v x
        exact h (Fin.snoc v x)

def allTuple {m : ℕ} : (r : ℕ) → FOFormula (m + r) → FOFormula m
  | 0, φ => φ
  | r + 1, φ => allTuple r (.all φ)

theorem holds_allTuple {M : Type*} [ExpArith M] {m r : ℕ}
    (φ : FOFormula (m + r)) (v : Fin m → M) :
    FOHolds (allTuple r φ) v ↔ ∀ w : Fin r → M, FOHolds φ (Fin.append v w) := by
  induction r with
  | zero =>
      have henv (w : Fin 0 → M) : Fin.append v w = v := by
        ext i
        exact Fin.append_left v w i
      simp only [allTuple, henv]
      exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | succ r ih =>
      rw [allTuple, ih]
      constructor
      · intro h w
        have hw := h (Fin.init w) (w (Fin.last r))
        simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hw
      · intro h w x
        simpa only [Fin.append_snoc] using h (Fin.snoc w x)

structure UniformFormula (r : ℕ) where
  eval : {M : Type u} → [ExpArith M] → (Fin r → M) → Prop
  formula : FOFormula r
  holds_iff : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
    (v : Fin r → M), FOHolds formula v ↔ eval v

namespace UniformFormula

def of_formula {r : ℕ} (φ : FOFormula r) : UniformFormula.{u} r :=
  ⟨fun v ↦ FOHolds φ v, φ, fun _ _ ↦ Iff.rfl⟩

def of_bounded {r : ℕ} (P : UniformBoundedPredicate.{u} r) : UniformFormula.{u} r :=
  ⟨P.eval, P.formula, P.holds_iff⟩

def and {r : ℕ} (P Q : UniformFormula.{u} r) : UniformFormula.{u} r where
  eval := fun v ↦ P.eval v ∧ Q.eval v
  formula := P.formula.and Q.formula
  holds_iff := by
    intro M _ hI0 v
    exact (L2Formula.holds_and _ _ _ _).trans
      (and_congr (P.holds_iff hI0 v) (Q.holds_iff hI0 v))

def imp {r : ℕ} (P Q : UniformFormula.{u} r) : UniformFormula.{u} r where
  eval := fun v ↦ P.eval v → Q.eval v
  formula := .imp P.formula Q.formula
  holds_iff := by
    intro M _ hI0 v
    exact imp_congr (P.holds_iff hI0 v) (Q.holds_iff hI0 v)

def not {r : ℕ} (P : UniformFormula.{u} r) : UniformFormula.{u} r where
  eval := fun v ↦ ¬ P.eval v
  formula := P.formula.not
  holds_iff := by intro M _ hI0 v; exact not_congr (P.holds_iff hI0 v)

def all {r : ℕ} (P : UniformFormula.{u} (r + 1)) : UniformFormula.{u} r where
  eval := fun v ↦ ∀ x, P.eval (Fin.snoc v x)
  formula := P.formula.all
  holds_iff := by intro M _ hI0 v; exact forall_congr' fun x ↦ P.holds_iff hI0 _

def ex {r : ℕ} (P : UniformFormula.{u} (r + 1)) : UniformFormula.{u} r where
  eval := fun v ↦ ∃ x, P.eval (Fin.snoc v x)
  formula := P.formula.ex
  holds_iff := by
    intro M _ hI0 v
    exact (L2Formula.holds_ex _ _ _).trans (exists_congr fun x ↦ P.holds_iff hI0 _)

def allTuple {m r : ℕ} (P : UniformFormula.{u} (m + r)) : UniformFormula.{u} m where
  eval := fun v ↦ ∀ w : Fin r → _, P.eval (Fin.append v w)
  formula := FirstOrderProof.allTuple r P.formula
  holds_iff := by
    intro M _ hI0 v
    exact (holds_allTuple _ _).trans (forall_congr' fun w ↦ P.holds_iff hI0 _)

def allFin {r k : ℕ} (P : Fin k → UniformFormula.{u} r) : UniformFormula.{u} r where
  eval := fun v ↦ ∀ i, (P i).eval v
  formula := UniformBounded.conjoin (fun i ↦ (P i).formula)
  holds_iff := by
    intro M _ hI0 v
    exact (UniformBounded.holds_conjoin _ _).trans
      (forall_congr' fun i ↦ (P i).holds_iff hI0 v)

def rename {r p : ℕ} (P : UniformFormula.{u} r) (ρ : Fin r → Fin p) :
    UniformFormula.{u} p where
  eval := fun v ↦ P.eval (v ∘ ρ)
  formula := P.formula.renameVars ρ
  holds_iff := by
    intro M _ hI0 v
    exact (L2Formula.holds_renameVars _ _ _ _).trans (P.holds_iff hI0 _)

def comp {r p : ℕ} (P : UniformFormula.{u} r)
    (G : Fin r → UniformBoundedFunction.{u} p) : UniformFormula.{u} p := by
  let B : L2Term p := UniformBounded.termSum (fun i ↦ (G i).bound)
  let ρG (i : Fin r) : Fin (p + 1) → Fin (p + r) :=
    Fin.snoc (fun j ↦ Fin.castAdd r j) (Fin.natAdd p i)
  let ψ : FOFormula (p + r) := .and (P.formula.renameVars (Fin.natAdd p))
    (UniformBounded.conjoin (fun i ↦ (G i).graph.renameVars (ρG i)))
  refine { eval := fun v ↦ P.eval (fun i ↦ (G i).eval v)
           formula := UniformBounded.boundedExs r B ψ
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

def exUnique {r : ℕ} (P : UniformFormula.{u} (r + 1)) : UniformFormula.{u} r := by
  let ρ : Fin (r + 1) → Fin (r + 2) :=
    Fin.snoc (fun j ↦ j.castSucc.castSucc) (Fin.last (r + 1))
  refine {
    eval := fun v ↦ ∃! x, P.eval (Fin.snoc v x)
    formula := L2Formula.ex (.and P.formula (.all (.imp (P.formula.renameVars ρ)
      (.eq (.var (Fin.last (r + 1))) (.var (Fin.last r).castSucc)))))
    holds_iff := ?_ }
  intro M _ hI0 v
  have henv (x y : M) : Fin.snoc (Fin.snoc v x) y ∘ ρ = Fin.snoc v y := by
    ext j
    cases j using Fin.lastCases <;> simp [ρ]
  simp only [FOHolds, L2Formula.holds_ex, L2Formula.holds_and,
    L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_renameVars,
    L2Formula.holds_eq, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, henv]
  change (∃ x, FOHolds P.formula (Fin.snoc v x) ∧
    ∀ y, FOHolds P.formula (Fin.snoc v y) → y = x) ↔ _
  simp_rw [P.holds_iff hI0]
  rfl

variable {M : Type u} [ExpArith M] {r : ℕ}

@[simp] theorem eval_and (P Q : UniformFormula.{u} r) (v : Fin r → M) :
    (P.and Q).eval v ↔ P.eval v ∧ Q.eval v := Iff.rfl
@[simp] theorem eval_imp (P Q : UniformFormula.{u} r) (v : Fin r → M) :
    (P.imp Q).eval v ↔ (P.eval v → Q.eval v) := Iff.rfl
@[simp] theorem eval_not (P : UniformFormula.{u} r) (v : Fin r → M) :
    P.not.eval v ↔ ¬ P.eval v := Iff.rfl
@[simp] theorem eval_all (P : UniformFormula.{u} (r + 1)) (v : Fin r → M) :
    P.all.eval v ↔ ∀ x, P.eval (Fin.snoc v x) := Iff.rfl
@[simp] theorem eval_ex (P : UniformFormula.{u} (r + 1)) (v : Fin r → M) :
    P.ex.eval v ↔ ∃ x, P.eval (Fin.snoc v x) := Iff.rfl
@[simp] theorem eval_allTuple {k : ℕ} (P : UniformFormula.{u} (r + k)) (v : Fin r → M) :
    P.allTuple.eval v ↔ ∀ w : Fin k → M, P.eval (Fin.append v w) := Iff.rfl
@[simp] theorem eval_allFin {k : ℕ} (P : Fin k → UniformFormula.{u} r) (v : Fin r → M) :
    (allFin P).eval v ↔ ∀ i, (P i).eval v := Iff.rfl
@[simp] theorem eval_rename {p : ℕ} (P : UniformFormula.{u} p) (ρ : Fin p → Fin r)
    (v : Fin r → M) : (P.rename ρ).eval v ↔ P.eval (v ∘ ρ) := Iff.rfl
@[simp] theorem eval_comp {p : ℕ} (P : UniformFormula.{u} p)
    (G : Fin p → UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (P.comp G).eval v ↔ P.eval (fun i ↦ (G i).eval v) := Iff.rfl
@[simp] theorem eval_exUnique (P : UniformFormula.{u} (r + 1)) (v : Fin r → M) :
    P.exUnique.eval v ↔ ∃! x, P.eval (Fin.snoc v x) := Iff.rfl

end UniformFormula
end Pigeonhole_Principle.FirstOrderProof
