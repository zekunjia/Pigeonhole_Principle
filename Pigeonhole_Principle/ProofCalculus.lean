module

public import Pigeonhole_Principle.Arithmetic

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

abbrev Theory := Set (FOFormula 0)

def sentenceIn {m : ℕ} (φ : FOFormula 0) : FOFormula m :=
  φ.renameVars Fin.elim0

inductive Derivation (T : Theory) :
    {m : ℕ} → List (FOFormula m) → FOFormula m → Type
  | hypothesis {m : ℕ} {Γ : List (FOFormula m)} {φ : FOFormula m}
      (h : φ ∈ Γ) : Derivation T Γ φ
  | theory {m : ℕ} {Γ : List (FOFormula m)} {φ : FOFormula 0}
      (h : φ ∈ T) : Derivation T Γ (sentenceIn φ)
  | impIntro {m : ℕ} {Γ : List (FOFormula m)} {φ ψ : FOFormula m}
      (d : Derivation T (φ :: Γ) ψ) : Derivation T Γ (.imp φ ψ)
  | impElim {m : ℕ} {Γ : List (FOFormula m)} {φ ψ : FOFormula m}
      (d : Derivation T Γ (.imp φ ψ)) (e : Derivation T Γ φ) : Derivation T Γ ψ
  | classicalContradiction {m : ℕ} {Γ : List (FOFormula m)} {φ : FOFormula m}
      (d : Derivation T (φ.not :: Γ) .falsum) : Derivation T Γ φ
  | allIntro {m : ℕ} {Γ : List (FOFormula m)} {φ : FOFormula (m + 1)}
      (d : Derivation T (Γ.map L2Formula.liftVar) φ) : Derivation T Γ (.all φ)
  | allElim {m : ℕ} {Γ : List (FOFormula m)} {φ : FOFormula (m + 1)}
      (d : Derivation T Γ (.all φ)) (t : L2Term m) : Derivation T Γ (φ.substLast t)
  | eqRefl {m : ℕ} {Γ : List (FOFormula m)} (t : L2Term m) :
      Derivation T Γ (.eq t t)
  | eqSubst {m : ℕ} {Γ : List (FOFormula m)} {φ : FOFormula (m + 1)}
      {s t : L2Term m} (d : Derivation T Γ (.eq s t))
      (e : Derivation T Γ (φ.substLast s)) : Derivation T Γ (φ.substLast t)

def Provable (T : Theory) (φ : FOFormula 0) : Prop :=
  Nonempty (Derivation T [] φ)

def ProvesTheory (T U : Theory) : Prop := ∀ φ ∈ U, Provable T φ

def Consistent (T : Theory) : Prop := ¬ Provable T .falsum

def ModelsTheory (T : Theory) (M : Type*) [ExpArith M] : Prop :=
  ∀ φ ∈ T, FOHolds (M := M) φ Fin.elim0

theorem term_subst_vars {m : ℕ} (t : L2Term m) : t.subst L2Term.var = t := by
  induction t <;> simp [L2Term.subst, *]

theorem liftSubst_vars (m : ℕ) :
    L2Term.liftSubst (L2Term.var : Fin m → L2Term m) = L2Term.var := by
  ext i
  cases i using Fin.lastCases <;>
    simp [L2Term.liftSubst_def, L2Term.lift_def, L2Term.rename]

theorem formula_subst_vars {m k : ℕ} (φ : L2Formula m k) : φ.substVars L2Term.var = φ := by
  induction φ with
  | falsum => rfl
  | eq s t => simp only [L2Formula.substVars, term_subst_vars]
  | le s t => simp only [L2Formula.substVars, term_subst_vars]
  | mem j t => simp only [L2Formula.substVars, term_subst_vars]
  | imp φ ψ ihφ ihψ => simp only [L2Formula.substVars, ihφ, ihψ]
  | all φ ih => simp only [L2Formula.substVars, liftSubst_vars, ih]

@[simp] theorem sentenceIn_zero (φ : FOFormula 0) : sentenceIn (m := 0) φ = φ := by
  unfold sentenceIn L2Formula.renameVars
  have h : (fun i : Fin 0 ↦ L2Term.var (Fin.elim0 i)) =
      (L2Term.var : Fin 0 → L2Term 0) := funext fun i ↦ Fin.elim0 i
  rw [h, formula_subst_vars]

theorem Provable.of_mem {T : Theory} {φ : FOFormula 0} (hφ : φ ∈ T) : Provable T φ := by
  have d : Derivation T [] (sentenceIn (m := 0) φ) := .theory hφ
  exact ⟨by simpa only [sentenceIn_zero] using d⟩

end Pigeonhole_Principle.FirstOrderProof
