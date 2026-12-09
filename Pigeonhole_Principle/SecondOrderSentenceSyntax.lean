module

public import Pigeonhole_Principle.RawArithmeticModels

@[expose] public section

namespace Pigeonhole_Principle.SecondOrderProof

open FirstOrderProof

inductive Formula : ℕ → ℕ → Type
  | arith {m k : ℕ} (φ : L2Formula m k) : Formula m k
  | imp {m k : ℕ} (φ ψ : Formula m k) : Formula m k
  | allNumber {m k : ℕ} (φ : Formula (m + 1) k) : Formula m k
  | allSet {m k : ℕ} (φ : Formula m (k + 1)) : Formula m k
  deriving DecidableEq

namespace Formula

def rawHolds {M : Type*} (A : RawArithmetic M) {m k : ℕ} (φ : Formula m k)
    (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) : Prop :=
  match φ with
  | .arith φ => A.HoldsWith φ v S
  | .imp φ ψ => rawHolds A φ v S 𝒮 → rawHolds A ψ v S 𝒮
  | .allNumber φ => ∀ x : M, rawHolds A φ (Fin.snoc v x) S 𝒮
  | .allSet φ => ∀ X : Set M, X ∈ 𝒮 → rawHolds A φ v (Fin.snoc S X) 𝒮

def Holds {M : Type*} [ExpArith M] {m k : ℕ} (φ : Formula m k)
    (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) : Prop :=
  match φ with
  | .arith φ => φ.Holds v S
  | .imp φ ψ => Holds φ v S 𝒮 → Holds ψ v S 𝒮
  | .allNumber φ => ∀ x : M, Holds φ (Fin.snoc v x) S 𝒮
  | .allSet φ => ∀ X : Set M, X ∈ 𝒮 → Holds φ v (Fin.snoc S X) 𝒮

theorem holds_expArith {M : Type*} (A : RawArithmetic M) (h : A.Laws)
    {m k : ℕ} (φ : Formula m k) (v : Fin m → M) (S : Fin k → Set M)
    (𝒮 : Set (Set M)) :
    letI := h.expArith
    φ.Holds v S 𝒮 ↔ φ.rawHolds A v S 𝒮 := by
  let := h.expArith
  induction φ with
  | arith φ => exact A.holdsWith_expArith h φ v S
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v S) (ihψ v S)
  | allNumber φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x) S
  | allSet φ ih => exact forall_congr' fun X ↦ imp_congr Iff.rfl (ih v (Fin.snoc S X))

def not {m k : ℕ} (φ : Formula m k) : Formula m k := .imp φ (.arith .falsum)
def and {m k : ℕ} (φ ψ : Formula m k) : Formula m k := (imp φ ψ.not).not
def or {m k : ℕ} (φ ψ : Formula m k) : Formula m k := .imp φ.not ψ
def iff {m k : ℕ} (φ ψ : Formula m k) : Formula m k := (imp φ ψ).and (imp ψ φ)
def exNumber {m k : ℕ} (φ : Formula (m + 1) k) : Formula m k := (allNumber φ.not).not
def exSet {m k : ℕ} (φ : Formula m (k + 1)) : Formula m k := (allSet φ.not).not

@[simp] theorem holds_arith {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (arith φ).Holds v S 𝒮 ↔ φ.Holds v S := Iff.rfl

@[simp] theorem holds_imp {M : Type*} [ExpArith M] {m k : ℕ}
    (φ ψ : Formula m k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (imp φ ψ).Holds v S 𝒮 ↔ (φ.Holds v S 𝒮 → ψ.Holds v S 𝒮) := Iff.rfl

@[simp] theorem holds_not {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : Formula m k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    φ.not.Holds v S 𝒮 ↔ ¬φ.Holds v S 𝒮 := Iff.rfl

@[simp] theorem holds_and {M : Type*} [ExpArith M] {m k : ℕ}
    (φ ψ : Formula m k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (φ.and ψ).Holds v S 𝒮 ↔ φ.Holds v S 𝒮 ∧ ψ.Holds v S 𝒮 := by
  simp [and]

@[simp] theorem holds_or {M : Type*} [ExpArith M] {m k : ℕ}
    (φ ψ : Formula m k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (φ.or ψ).Holds v S 𝒮 ↔ φ.Holds v S 𝒮 ∨ ψ.Holds v S 𝒮 := by
  classical
  simp [or, imp_iff_not_or]

@[simp] theorem holds_iff {M : Type*} [ExpArith M] {m k : ℕ}
    (φ ψ : Formula m k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (φ.iff ψ).Holds v S 𝒮 ↔ (φ.Holds v S 𝒮 ↔ ψ.Holds v S 𝒮) := by
  simp [iff, iff_iff_implies_and_implies]

@[simp] theorem holds_allNumber {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (allNumber φ).Holds v S 𝒮 ↔ ∀ x : M, φ.Holds (Fin.snoc v x) S 𝒮 := Iff.rfl

@[simp] theorem holds_allSet {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : Formula m (k + 1)) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    (allSet φ).Holds v S 𝒮 ↔ ∀ X : Set M, X ∈ 𝒮 → φ.Holds v (Fin.snoc S X) 𝒮 := Iff.rfl

@[simp] theorem holds_exNumber {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : Formula (m + 1) k) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    φ.exNumber.Holds v S 𝒮 ↔ ∃ x : M, φ.Holds (Fin.snoc v x) S 𝒮 := by
  simp [exNumber]

@[simp] theorem holds_exSet {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : Formula m (k + 1)) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    φ.exSet.Holds v S 𝒮 ↔ ∃ X : Set M, X ∈ 𝒮 ∧ φ.Holds v (Fin.snoc S X) 𝒮 := by
  simp [exSet]

def allNumbers {k : ℕ} : {m : ℕ} → Formula m k → Formula 0 k
  | 0, φ => φ
  | _ + 1, φ => allNumbers (.allNumber φ)

def allSets {m : ℕ} : {k : ℕ} → Formula m k → Formula m 0
  | 0, φ => φ
  | _ + 1, φ => allSets (.allSet φ)

theorem holds_allNumbers {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : Formula m k) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    φ.allNumbers.Holds Fin.elim0 S 𝒮 ↔ ∀ v : Fin m → M, φ.Holds v S 𝒮 := by
  induction m with
  | zero =>
      change φ.Holds Fin.elim0 S 𝒮 ↔ _
      constructor
      · intro h v
        have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        simpa only [hv] using h
      · intro h; exact h Fin.elim0
  | succ m ih =>
      rw [allNumbers, ih]
      constructor
      · intro h v
        simpa only [holds_allNumber, Fin.snoc_init_self] using
          h (Fin.init v) (v (Fin.last m))
      · intro h v x; exact h (Fin.snoc v x)

theorem holds_allSets {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : Formula m k) (v : Fin m → M) (𝒮 : Set (Set M)) :
    φ.allSets.Holds v Fin.elim0 𝒮 ↔
      ∀ S : Fin k → Set M, (∀ j, S j ∈ 𝒮) → φ.Holds v S 𝒮 := by
  induction k with
  | zero =>
      change φ.Holds v Fin.elim0 𝒮 ↔ _
      constructor
      · intro h S _
        have hS : S = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        simpa only [hS] using h
      · intro h; exact h Fin.elim0 (fun i ↦ Fin.elim0 i)
  | succ k ih =>
      rw [allSets, ih]
      constructor
      · intro h S hS
        simpa only [Fin.snoc_init_self] using
          h (Fin.init S) (fun j ↦ hS j.castSucc) (S (Fin.last k)) (hS (Fin.last k))
      · intro h S hS X hX
        apply h (Fin.snoc S X)
        intro j
        cases j using Fin.lastCases <;> simp [hS, hX]

end Formula

abbrev Theory := Set (Formula 0 0)

def ModelsTheory (T : Theory) (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ φ ∈ T, φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮

def ArithmeticTheory : Theory := Formula.arith '' FirstOrderProof.ExpArithmeticTheory

theorem modelsArithmeticTheory (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsTheory ArithmeticTheory M 𝒮 := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact FirstOrderProof.modelsExpArithmeticTheory M φ hφ

end Pigeonhole_Principle.SecondOrderProof
