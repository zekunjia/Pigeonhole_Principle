module

public import Pigeonhole_Principle.OracleArithmetic

@[expose] public section

open Pigeonhole_Principle

namespace L2Formula

def eraseSets : {m k : ℕ} → L2Formula m k → FOFormula m
  | _, _, .falsum => .falsum
  | _, _, .eq a b => .eq a b
  | _, _, .le a b => .le a b
  | _, _, .mem _ _ => .falsum
  | _, _, .imp φ ψ => .imp φ.eraseSets ψ.eraseSets
  | _, _, .all φ => .all φ.eraseSets

@[simp] theorem eraseSets_not {m k : ℕ} (φ : L2Formula m k) :
    φ.not.eraseSets = φ.eraseSets.not := rfl

@[simp] theorem eraseSets_ex {m k : ℕ} (φ : L2Formula (m + 1) k) :
    φ.ex.eraseSets = φ.eraseSets.ex := rfl

@[simp] theorem eraseSets_bdAllLe {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) :
    (bdAllLe b φ).eraseSets = bdAllLe b φ.eraseSets := rfl

@[simp] theorem eraseSets_bdExLe {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 1) k) :
    (bdExLe b φ).eraseSets = bdExLe b φ.eraseSets := rfl

theorem holds_eraseSets {M : Type*} [ExpArith M] {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) :
    FOHolds φ.eraseSets v ↔ φ.Holds v (fun _ ↦ (∅ : Set M)) := by
  induction φ with
  | falsum | eq | le | mem => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v) (ihψ v)
  | all φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x)

theorem IsSigma0.eraseSets {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0) :
    φ.eraseSets.IsSigma0 := by
  induction hφ with
  | falsum => exact .falsum
  | eq => exact .eq _ _
  | le => exact .le _ _
  | mem => exact .falsum
  | imp _ _ ihφ ihψ => exact .imp ihφ ihψ
  | bdAllLe b _ ih => exact .bdAllLe b ih
  | bdExLe b _ ih => exact .bdExLe b ih

theorem IsHier.eraseSets : ∀ {n : ℕ} {b : Bool} {m k : ℕ} {φ : L2Formula m k},
    IsHier b n φ → IsHier b n φ.eraseSets
  | 0, _, _, _, _, h => IsSigma0.eraseSets h
  | n + 1, true, _, _, _, h => by
    induction h with
    | base h => exact .base (IsHier.eraseSets (n := n) h)
    | ex _ ih => exact .ex ih
  | n + 1, false, _, _, _, h => by
    induction h with
    | base h => exact .base (IsHier.eraseSets (n := n) h)
    | all _ ih => exact .all ih

theorem IsSigma.eraseSets {n m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma n) :
    φ.eraseSets.IsSigma n := IsHier.eraseSets hφ

theorem IsPi.eraseSets {n m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsPi n) :
    φ.eraseSets.IsPi n := IsHier.eraseSets hφ

end L2Formula

namespace Pigeonhole_Principle

theorem oracleISigma_empty_of_firstOrder {n : ℕ} {M : Type*} [ExpArith M]
    (hI : ModelsFirstOrderISigma n M) : ModelsOracleISigma n M ∅ := by
  intro m k φ hφ v S hS
  have hSe : S = fun _ ↦ (∅ : Set M) := funext fun j ↦ Set.mem_singleton_iff.mp (hS j)
  subst S
  have h := hI φ.eraseSets hφ.eraseSets v
  simpa only [L2Formula.holds_eraseSets] using h

end Pigeonhole_Principle
