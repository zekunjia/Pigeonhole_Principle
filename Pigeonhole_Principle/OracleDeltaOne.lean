module

public import Pigeonhole_Principle.OracleCollectionClosure
public import Pigeonhole_Principle.OracleSetJoin

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

def OracleDeltaOneDefinable {q : ℕ} (Z : Set M) (P : (Fin q → M) → Prop) : Prop :=
  OracleSigmaDefinable 1 Z P ∧ OraclePiDefinable 1 Z P

def OracleDeltaOneSet (Z A : Set M) : Prop :=
  OracleDeltaOneDefinable Z (fun v : Fin 1 → M ↦ v 0 ∈ A)

def OracleDeltaOneIdeal (Z : Set M) : Set (Set M) := {A | OracleDeltaOneSet Z A}

namespace OracleDeltaOneDefinable

variable {q q' : ℕ} {P Q : (Fin q → M) → Prop}

theorem of_delta0 (hP : OracleDelta0Definable Z P) : OracleDeltaOneDefinable Z P :=
  ⟨OracleArithDefinable.of_delta0 hP, OracleArithDefinable.of_delta0 hP⟩

theorem congr (hP : OracleDeltaOneDefinable Z P) (h : ∀ v, P v ↔ Q v) :
    OracleDeltaOneDefinable Z Q := ⟨hP.1.congr h, hP.2.congr h⟩

theorem not (hP : OracleDeltaOneDefinable Z P) :
    OracleDeltaOneDefinable Z (fun v ↦ ¬ P v) := ⟨hP.2.not, hP.1.not⟩

theorem and (hP : OracleDeltaOneDefinable Z P) (hQ : OracleDeltaOneDefinable Z Q) :
    OracleDeltaOneDefinable Z (fun v ↦ P v ∧ Q v) :=
  ⟨hP.1.and hQ.1, hP.2.and hQ.2⟩

theorem or (hP : OracleDeltaOneDefinable Z P) (hQ : OracleDeltaOneDefinable Z Q) :
    OracleDeltaOneDefinable Z (fun v ↦ P v ∨ Q v) :=
  ⟨hP.1.or hQ.1, hP.2.or hQ.2⟩

theorem imp (hP : OracleDeltaOneDefinable Z P) (hQ : OracleDeltaOneDefinable Z Q) :
    OracleDeltaOneDefinable Z (fun v ↦ P v → Q v) :=
  (hP.not.or hQ).congr (fun _ ↦ by tauto)

theorem comp (hP : OracleDeltaOneDefinable Z P)
    (f : Fin q → (Fin q' → M) → M) (hf : ∀ j, Delta0Function (f j)) :
    OracleDeltaOneDefinable Z (fun v ↦ P (fun j ↦ f j v)) :=
  ⟨hP.1.comp f hf, hP.2.comp f hf⟩

theorem bounded_all {P : (Fin (q + 1) → M) → Prop} {b : (Fin q → M) → M}
    (hP : OracleDeltaOneDefinable Z P) (hI : ModelsOracleISigma 1 M Z)
    (hb : TermDefinable b) :
    OracleDeltaOneDefinable Z (fun v ↦ ∀ x < b v, P (Fin.snoc v x)) :=
  ⟨OracleSigmaDefinable.bounded_all hP.1 hI hb,
    OraclePiDefinable.bounded_all hP.2 hb⟩

theorem bounded_ex {P : (Fin (q + 1) → M) → Prop} {b : (Fin q → M) → M}
    (hP : OracleDeltaOneDefinable Z P) (hI : ModelsOracleISigma 1 M Z)
    (hb : TermDefinable b) :
    OracleDeltaOneDefinable Z (fun v ↦ ∃ x < b v, P (Fin.snoc v x)) :=
  ⟨OracleSigmaDefinable.bounded_ex hP.1 hb,
    OraclePiDefinable.bounded_ex hP.2 hI hb⟩

end OracleDeltaOneDefinable

namespace OracleDeltaOneSet

theorem self (Z : Set M) : OracleDeltaOneSet Z Z :=
  OracleDeltaOneDefinable.of_delta0
    ((OracleDelta0Definable.of_formula (.mem 0 (.var 0)) (.mem _ _)).congr
      (fun _ ↦ Iff.rfl))

theorem empty (Z : Set M) : OracleDeltaOneSet Z ∅ :=
  OracleDeltaOneDefinable.of_delta0 OracleDelta0Definable.falsity

theorem even {A : Set M} (hA : OracleDeltaOneSet Z A) :
    OracleDeltaOneSet Z (OracleEven A) := by
  have h := hA.comp ![fun v : Fin 1 → M ↦ 2 * v 0]
    (by intro j; fin_cases j; exact (Delta0Function.const 2).mul (.var 0))
  exact h.congr (fun _ ↦ Iff.rfl)

theorem odd {A : Set M} (hA : OracleDeltaOneSet Z A) :
    OracleDeltaOneSet Z (OracleOdd A) := by
  have h := hA.comp ![fun v : Fin 1 → M ↦ 2 * v 0 + 1]
    (by intro j; fin_cases j; exact ((Delta0Function.const 2).mul (.var 0)).add (.const 1))
  exact h.congr (fun _ ↦ Iff.rfl)

end OracleDeltaOneSet

namespace OracleSigmaDefinable

theorem specialize_params {p q : ℕ} {P : (Fin (p + q) → M) → Prop}
    (hP : OracleSigmaDefinable 1 Z P) (a : Fin p → M) :
    OracleSigmaDefinable 1 Z (fun v ↦ P (Fin.append a v)) := by
  let f : Fin (p + q) → (Fin q → M) → M :=
    Fin.addCases (fun j ↦ fun _ ↦ a j) (fun j ↦ fun v ↦ v j)
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [f, Fin.addCases_left] using Delta0Function.const (n := q) (a i)
    · simpa only [f, Fin.addCases_right] using Delta0Function.var (M := M) i
  exact (hP.comp f hf).congr (fun v ↦ by
    have henv : (fun j ↦ f j v) = Fin.append a v := by
      ext j
      exact Fin.addCases (fun _ ↦ by simp [f]) (fun _ ↦ by simp [f]) j
    rw [henv])

end OracleSigmaDefinable

namespace OraclePiDefinable

theorem specialize_params {p q : ℕ} {P : (Fin (p + q) → M) → Prop}
    (hP : OraclePiDefinable 1 Z P) (a : Fin p → M) :
    OraclePiDefinable 1 Z (fun v ↦ P (Fin.append a v)) :=
  (OracleSigmaDefinable.specialize_params hP.not a).not.congr (fun _ ↦ not_not)

end OraclePiDefinable

theorem oracleDeltaOne_bounded_formula (hI : ModelsOracleISigma 1 M Z)
    {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0)
    (S : Fin k → Set M) (hS : ∀ j, OracleDeltaOneSet Z (S j)) :
    OracleDeltaOneDefinable Z (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | falsum => exact .of_delta0 OracleDelta0Definable.falsity
  | eq t u => exact .of_delta0 (.of_delta0 (Delta0Definable.term_eq t u))
  | le t u => exact .of_delta0 (.of_delta0 (Delta0Definable.term_le t u))
  | mem j t =>
    exact ((hS j).comp ![fun v ↦ t.eval v]
      (by intro i; fin_cases i; exact (TermDefinable.of_term t).delta0Function)).congr
        (fun _ ↦ Iff.rfl)
  | imp _ _ ih₁ ih₂ => exact (ih₁ S hS).imp (ih₂ S hS)
  | bdAllLe b _ ih =>
    exact ((ih S hS).bounded_all hI
      ((TermDefinable.of_term b).add (.const 1))).congr
        (fun v ↦ by simp only [L2Formula.holds_bdAllLe, lt_add_one_iff])
  | bdExLe b _ ih =>
    exact ((ih S hS).bounded_ex hI
      ((TermDefinable.of_term b).add (.const 1))).congr
        (fun v ↦ by simp only [L2Formula.holds_bdExLe, lt_add_one_iff])

theorem oracleDeltaOne_sigma_formula (hI : ModelsOracleISigma 1 M Z)
    {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma 1)
    (S : Fin k → Set M) (hS : ∀ j, OracleDeltaOneSet Z (S j)) :
    OracleSigmaDefinable 1 Z (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h => exact (oracleDeltaOne_bounded_formula hI h S hS).1
  | ex _ ih =>
    exact (ih S hS).ex.congr (fun _ ↦ (L2Formula.holds_ex _ _ _).symm)

theorem oracleDeltaOne_pi_formula (hI : ModelsOracleISigma 1 M Z)
    {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsPi 1)
    (S : Fin k → Set M) (hS : ∀ j, OracleDeltaOneSet Z (S j)) :
    OraclePiDefinable 1 Z (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h => exact (oracleDeltaOne_bounded_formula hI h S hS).2
  | all _ ih =>
    exact (ih S hS).all.congr (fun _ ↦ (L2Formula.holds_all _ _ _).symm)

end Pigeonhole_Principle
