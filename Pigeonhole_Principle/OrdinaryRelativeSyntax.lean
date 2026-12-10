module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/SecondOrderModel.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptations: the `ModelsISigma` scheme (unfolding `ModelsInduction`)
and `ModelsDelta1CA` are restricted to formulas without exponentiation by
adding `FormulaIsOrdinary` hypotheses.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.RawArithmeticModels

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open FirstOrderProof

def TermIsOrdinary {m : ℕ} : L2Term m → Prop
  | .var _ | .zero | .one => True
  | .add t s | .mul t s => TermIsOrdinary t ∧ TermIsOrdinary s
  | .exp2 _ => False

def FormulaIsOrdinary {m k : ℕ} : L2Formula m k → Prop
  | .falsum => True
  | .eq t s | .le t s => TermIsOrdinary t ∧ TermIsOrdinary s
  | .mem _ t => TermIsOrdinary t
  | .imp φ ψ => FormulaIsOrdinary φ ∧ FormulaIsOrdinary ψ
  | .all φ => FormulaIsOrdinary φ

namespace TermIsOrdinary

theorem rename {m q : ℕ} {t : L2Term m} (h : TermIsOrdinary t) (ρ : Fin m → Fin q) :
    TermIsOrdinary (t.rename ρ) := by
  induction t <;> simp_all [TermIsOrdinary, L2Term.rename]

theorem lift {m : ℕ} {t : L2Term m} (h : TermIsOrdinary t) : TermIsOrdinary t.lift :=
  h.rename Fin.castSucc

theorem subst {m q : ℕ} {t : L2Term m} (h : TermIsOrdinary t)
    (σ : Fin m → L2Term q) (hσ : ∀ i, TermIsOrdinary (σ i)) :
    TermIsOrdinary (t.subst σ) := by
  induction t <;> simp_all [TermIsOrdinary, L2Term.subst]

theorem liftSubst {m q : ℕ} (σ : Fin m → L2Term q) (hσ : ∀ i, TermIsOrdinary (σ i)) :
    ∀ i, TermIsOrdinary (L2Term.liftSubst σ i) := by
  intro i
  cases i using Fin.lastCases <;> simp only [L2Term.liftSubst, Fin.snoc_last, Fin.snoc_castSucc]
  · trivial
  · exact (hσ _).lift

theorem natLit {m : ℕ} (n : ℕ) : TermIsOrdinary (L2Term.natLit n : L2Term m) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

end TermIsOrdinary

namespace FormulaIsOrdinary

theorem not {m k : ℕ} {φ : L2Formula m k} (h : FormulaIsOrdinary φ) :
    FormulaIsOrdinary φ.not := ⟨h, trivial⟩

theorem and {m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : FormulaIsOrdinary φ) (hψ : FormulaIsOrdinary ψ) :
    FormulaIsOrdinary (φ.and ψ) := ⟨⟨hφ, hψ.not⟩, trivial⟩

theorem or {m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : FormulaIsOrdinary φ) (hψ : FormulaIsOrdinary ψ) :
    FormulaIsOrdinary (φ.or ψ) := ⟨hφ.not, hψ⟩

theorem iff {m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : FormulaIsOrdinary φ) (hψ : FormulaIsOrdinary ψ) :
    FormulaIsOrdinary (φ.iff ψ) := and ⟨hφ, hψ⟩ ⟨hψ, hφ⟩

theorem ex {m k : ℕ} {φ : L2Formula (m + 1) k} (h : FormulaIsOrdinary φ) :
    FormulaIsOrdinary φ.ex := ⟨h.not, trivial⟩

theorem bdAllLe {m k : ℕ} {φ : L2Formula (m + 1) k} {t : L2Term m}
    (hφ : FormulaIsOrdinary φ) (ht : TermIsOrdinary t) :
    FormulaIsOrdinary (.bdAllLe t φ) := ⟨⟨trivial, ht.lift⟩, hφ⟩

theorem bdExLe {m k : ℕ} {φ : L2Formula (m + 1) k} {t : L2Term m}
    (hφ : FormulaIsOrdinary φ) (ht : TermIsOrdinary t) :
    FormulaIsOrdinary (.bdExLe t φ) := (hφ.not.bdAllLe ht).not

theorem substVars {m q k : ℕ} {φ : L2Formula m k} (h : FormulaIsOrdinary φ)
    (σ : Fin m → L2Term q) (hσ : ∀ i, TermIsOrdinary (σ i)) :
    FormulaIsOrdinary (φ.substVars σ) := by
  induction φ generalizing q with
  | falsum => trivial
  | eq t s => exact ⟨h.1.subst σ hσ, h.2.subst σ hσ⟩
  | le t s => exact ⟨h.1.subst σ hσ, h.2.subst σ hσ⟩
  | mem j t => exact h.subst σ hσ
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1 σ hσ, ihψ h.2 σ hσ⟩
  | all φ ih => exact ih h _ (TermIsOrdinary.liftSubst σ hσ)

theorem renameVars {m q k : ℕ} {φ : L2Formula m k} (h : FormulaIsOrdinary φ)
    (ρ : Fin m → Fin q) : FormulaIsOrdinary (φ.renameVars ρ) := by
  rw [L2Formula.renameVars_def]
  exact h.substVars _ (fun _ ↦ trivial)

theorem mapParams {m k l : ℕ} {φ : L2Formula m k} (h : FormulaIsOrdinary φ)
    (ρ : Fin k → Fin l) : FormulaIsOrdinary (φ.mapParams ρ) := by
  induction φ with
  | falsum => trivial
  | eq t s => exact h
  | le t s => exact h
  | mem i t => exact h
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1 ρ, ihψ h.2 ρ⟩
  | all φ ih => exact ih h ρ

end FormulaIsOrdinary

structure AgreeOrdinary {M : Type*} (A B : RawArithmetic M) : Prop where
  zero : A.zero = B.zero
  one : A.one = B.one
  add : A.add = B.add
  mul : A.mul = B.mul
  le : A.le = B.le

theorem ordinary_evalTerm_eq {M : Type*} {A B : RawArithmetic M}
    (hAB : AgreeOrdinary A B) {m : ℕ} {t : L2Term m} (ht : TermIsOrdinary t)
    (v : Fin m → M) : A.evalTerm v t = B.evalTerm v t := by
  induction t with
  | var i => rfl
  | zero => exact hAB.zero
  | one => exact hAB.one
  | add t s iht ihs =>
      simp only [RawArithmetic.evalTerm, hAB.add, iht ht.1, ihs ht.2]
  | mul t s iht ihs =>
      simp only [RawArithmetic.evalTerm, hAB.mul, iht ht.1, ihs ht.2]
  | exp2 t _ => exact ht.elim

theorem ordinary_holdsWith_iff {M : Type*} {A B : RawArithmetic M}
    (hAB : AgreeOrdinary A B) {m k : ℕ} {φ : L2Formula m k} (hφ : FormulaIsOrdinary φ)
    (v : Fin m → M) (S : Fin k → Set M) : A.HoldsWith φ v S ↔ B.HoldsWith φ v S := by
  induction φ with
  | falsum => rfl
  | eq t s => simp only [RawArithmetic.HoldsWith,
      ordinary_evalTerm_eq hAB hφ.1, ordinary_evalTerm_eq hAB hφ.2]
  | le t s => simp only [RawArithmetic.HoldsWith, hAB.le,
      ordinary_evalTerm_eq hAB hφ.1, ordinary_evalTerm_eq hAB hφ.2]
  | mem i t => simp only [RawArithmetic.HoldsWith, ordinary_evalTerm_eq hAB hφ]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1 v S) (ihψ hφ.2 v S)
  | all φ ih => exact forall_congr' fun x ↦ ih hφ (Fin.snoc v x) S

def ModelsOrdinaryISigma (n : ℕ) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ {m k : ℕ} (φ : L2Formula (m + 1) k), φ.IsSigma n → FormulaIsOrdinary φ →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      φ.Holds (Fin.snoc v 0) S →
      (∀ x : M, φ.Holds (Fin.snoc v x) S → φ.Holds (Fin.snoc v (x + 1)) S) →
      ∀ x : M, φ.Holds (Fin.snoc v x) S

def ModelsOrdinaryDelta1CA (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ {m k : ℕ} (φ ψ : L2Formula (m + 1) k), φ.IsSigma 1 → ψ.IsPi 1 →
    FormulaIsOrdinary φ → FormulaIsOrdinary ψ →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      (∀ x : M, φ.Holds (Fin.snoc v x) S ↔ ψ.Holds (Fin.snoc v x) S) →
      {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮

def ModelsOrdinaryRCA0 (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  (ModelsOrdinaryISigma 0 M 𝒮 ∧ ModelsOrdinaryDelta1CA M 𝒮) ∧
    ModelsOrdinaryISigma 1 M 𝒮

end Pigeonhole_Principle.OrdinaryRelative
