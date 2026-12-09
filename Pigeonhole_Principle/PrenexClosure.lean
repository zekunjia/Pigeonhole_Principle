module

public import Pigeonhole_Principle.Hierarchy

@[expose] public section

namespace Pigeonhole_Principle

open L2Formula

private theorem sigma_base_and.{u} {n : ℕ}
    (hbase : ∀ {m k : ℕ} {φ ψ : L2Formula m k}, φ.IsPi n → ψ.IsPi n →
      ∃ χ : L2Formula m k, χ.IsPi n ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S)
    {m k : ℕ} {ψ : L2Formula m k} (hψ : ψ.IsSigma (n + 1)) :
    ∀ φ : L2Formula m k, φ.IsPi n →
      ∃ χ : L2Formula m k, χ.IsSigma (n + 1) ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S := by
  induction hψ with
  | base hψ =>
    intro φ hφ
    obtain ⟨χ, hχ, heq⟩ := hbase hφ hψ
    exact ⟨χ, .base hχ, heq⟩
  | ex _ ih =>
    intro φ hφ
    obtain ⟨χ, hχ, heq⟩ := ih φ.liftVar hφ.liftVar
    refine ⟨χ.ex, hχ.ex, fun M _ v S ↦ ?_⟩
    simp only [holds_ex]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hp, hq⟩ := (heq M (Fin.snoc v x) S).mp hx
      exact ⟨(holds_liftVar φ v x S).mp hp, x, hq⟩
    · rintro ⟨hp, x, hq⟩
      exact ⟨x, (heq M (Fin.snoc v x) S).mpr
        ⟨(holds_liftVar φ v x S).mpr hp, hq⟩⟩

private theorem sigma_and_step.{u} {n : ℕ}
    (hbase : ∀ {m k : ℕ} {φ ψ : L2Formula m k}, φ.IsPi n → ψ.IsPi n →
      ∃ χ : L2Formula m k, χ.IsPi n ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S)
    {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma (n + 1)) :
    ∀ ψ : L2Formula m k, ψ.IsSigma (n + 1) →
      ∃ χ : L2Formula m k, χ.IsSigma (n + 1) ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S := by
  induction hφ with
  | base hφ =>
    intro ψ hψ
    exact sigma_base_and hbase hψ _ hφ
  | ex _ ih =>
    intro ψ hψ
    obtain ⟨χ, hχ, heq⟩ := ih ψ.liftVar hψ.liftVar
    refine ⟨χ.ex, hχ.ex, fun M _ v S ↦ ?_⟩
    simp only [holds_ex]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hp, hq⟩ := (heq M (Fin.snoc v x) S).mp hx
      exact ⟨⟨x, hp⟩, (holds_liftVar ψ v x S).mp hq⟩
    · rintro ⟨⟨x, hp⟩, hq⟩
      exact ⟨x, (heq M (Fin.snoc v x) S).mpr
        ⟨hp, (holds_liftVar ψ v x S).mpr hq⟩⟩

private theorem pi_base_and.{u} {n : ℕ}
    (hbase : ∀ {m k : ℕ} {φ ψ : L2Formula m k}, φ.IsSigma n → ψ.IsSigma n →
      ∃ χ : L2Formula m k, χ.IsSigma n ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S)
    {m k : ℕ} {ψ : L2Formula m k} (hψ : ψ.IsPi (n + 1)) :
    ∀ φ : L2Formula m k, φ.IsSigma n →
      ∃ χ : L2Formula m k, χ.IsPi (n + 1) ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S := by
  induction hψ with
  | base hψ =>
    intro φ hφ
    obtain ⟨χ, hχ, heq⟩ := hbase hφ hψ
    exact ⟨χ, .base hχ, heq⟩
  | all _ ih =>
    intro φ hφ
    obtain ⟨χ, hχ, heq⟩ := ih φ.liftVar hφ.liftVar
    refine ⟨χ.all, hχ.all, fun M _ v S ↦ ?_⟩
    simp only [holds_all]
    constructor
    · intro h
      exact ⟨(holds_liftVar φ v 0 S).mp ((heq M (Fin.snoc v 0) S).mp (h 0)).1,
        fun x ↦ ((heq M (Fin.snoc v x) S).mp (h x)).2⟩
    · rintro ⟨hp, hq⟩ x
      exact (heq M (Fin.snoc v x) S).mpr
        ⟨(holds_liftVar φ v x S).mpr hp, hq x⟩

private theorem pi_and_step.{u} {n : ℕ}
    (hbase : ∀ {m k : ℕ} {φ ψ : L2Formula m k}, φ.IsSigma n → ψ.IsSigma n →
      ∃ χ : L2Formula m k, χ.IsSigma n ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S)
    {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsPi (n + 1)) :
    ∀ ψ : L2Formula m k, ψ.IsPi (n + 1) →
      ∃ χ : L2Formula m k, χ.IsPi (n + 1) ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S := by
  induction hφ with
  | base hφ =>
    intro ψ hψ
    exact pi_base_and hbase hψ _ hφ
  | all _ ih =>
    intro ψ hψ
    obtain ⟨χ, hχ, heq⟩ := ih ψ.liftVar hψ.liftVar
    refine ⟨χ.all, hχ.all, fun M _ v S ↦ ?_⟩
    simp only [holds_all]
    constructor
    · intro h
      exact ⟨fun x ↦ ((heq M (Fin.snoc v x) S).mp (h x)).1,
        (holds_liftVar ψ v 0 S).mp ((heq M (Fin.snoc v 0) S).mp (h 0)).2⟩
    · rintro ⟨hp, hq⟩ x
      exact (heq M (Fin.snoc v x) S).mpr
        ⟨hp x, (holds_liftVar ψ v x S).mpr hq⟩

theorem exists_isHier_and.{u} {b : Bool} {n m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : IsHier b n φ) (hψ : IsHier b n ψ) :
    ∃ χ : L2Formula m k, IsHier b n χ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S := by
  induction n generalizing b m k with
  | zero => exact ⟨φ.and ψ, hφ.and hψ, fun _ _ v S ↦ holds_and φ ψ v S⟩
  | succ n ih =>
    cases b with
    | true => exact sigma_and_step (fun hp hq ↦ ih (b := false) hp hq) hφ ψ hψ
    | false => exact pi_and_step (fun hp hq ↦ ih (b := true) hp hq) hφ ψ hψ

theorem exists_isSigma_and.{u} {n m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : φ.IsSigma n) (hψ : ψ.IsSigma n) :
    ∃ χ : L2Formula m k, χ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S :=
  exists_isHier_and hφ hψ

theorem exists_isPi_and.{u} {n m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : φ.IsPi n) (hψ : ψ.IsPi n) :
    ∃ χ : L2Formula m k, χ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        χ.Holds v S ↔ φ.Holds v S ∧ ψ.Holds v S :=
  exists_isHier_and hφ hψ

theorem exists_isHier_or.{u} {b : Bool} {n m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : IsHier b n φ) (hψ : IsHier b n ψ) :
    ∃ χ : L2Formula m k, IsHier b n χ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        χ.Holds v S ↔ φ.Holds v S ∨ ψ.Holds v S := by
  obtain ⟨φ', hφ', hφeq⟩ := exists_isHier_not.{u} hφ
  obtain ⟨ψ', hψ', hψeq⟩ := exists_isHier_not.{u} hψ
  obtain ⟨ξ, hξ, hξeq⟩ := exists_isHier_and.{u} hφ' hψ'
  obtain ⟨χ, hχ, hχeq⟩ := exists_isHier_not.{u} hξ
  refine ⟨χ, by simpa using hχ, fun M _ v S ↦ ?_⟩
  rw [hχeq M v S, hξeq M v S, hφeq M v S, hψeq M v S]
  tauto

theorem exists_isSigma_or.{u} {n m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : φ.IsSigma n) (hψ : ψ.IsSigma n) :
    ∃ χ : L2Formula m k, χ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        χ.Holds v S ↔ φ.Holds v S ∨ ψ.Holds v S :=
  exists_isHier_or hφ hψ

theorem exists_isPi_or.{u} {n m k : ℕ} {φ ψ : L2Formula m k}
    (hφ : φ.IsPi n) (hψ : ψ.IsPi n) :
    ∃ χ : L2Formula m k, χ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        χ.Holds v S ↔ φ.Holds v S ∨ ψ.Holds v S :=
  exists_isHier_or hφ hψ

end Pigeonhole_Principle
