module

public import Pigeonhole_Principle.Arithmetic

@[expose] public section

namespace Pigeonhole_Principle

open L2Formula

private theorem exClosure_and_sigma0.{u} {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ →
      ∀ (α : L2Formula m k), α.IsSigma0 →
      ∃ ψ : L2Formula m k, P ψ ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          ψ.Holds v S ↔ φ.Holds v S ∧ α.Holds v S)
    {m k : ℕ} {φ : L2Formula m k} (hφ : IsExClosure P φ)
    (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, IsExClosure P ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ φ.Holds v S ∧ α.Holds v S := by
  induction hφ with
  | base h =>
    obtain ⟨ψ, hψ, heq⟩ := hP h α hα
    exact ⟨ψ, .base hψ, heq⟩
  | ex _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih α.liftVar hα.liftVar
    refine ⟨ψ.ex, .ex hψ, fun M _ v S ↦ ?_⟩
    simp only [holds_ex]
    constructor
    · rintro ⟨x, hx⟩
      have hx' := (heq M (Fin.snoc v x) S).mp hx
      exact ⟨⟨x, hx'.1⟩, (holds_liftVar α v x S).mp hx'.2⟩
    · rintro ⟨⟨x, hx⟩, ha⟩
      exact ⟨x, (heq M (Fin.snoc v x) S).mpr
        ⟨hx, (holds_liftVar α v x S).mpr ha⟩⟩

private theorem allClosure_and_sigma0.{u} {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ →
      ∀ (α : L2Formula m k), α.IsSigma0 →
      ∃ ψ : L2Formula m k, P ψ ∧
        ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
          ψ.Holds v S ↔ φ.Holds v S ∧ α.Holds v S)
    {m k : ℕ} {φ : L2Formula m k} (hφ : IsAllClosure P φ)
    (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, IsAllClosure P ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ φ.Holds v S ∧ α.Holds v S := by
  induction hφ with
  | base h =>
    obtain ⟨ψ, hψ, heq⟩ := hP h α hα
    exact ⟨ψ, .base hψ, heq⟩
  | all _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih α.liftVar hα.liftVar
    refine ⟨ψ.all, .all hψ, fun M _ v S ↦ ?_⟩
    simp only [holds_all]
    constructor
    · intro h
      exact ⟨fun x ↦ ((heq M (Fin.snoc v x) S).mp (h x)).1,
        (holds_liftVar α v 0 S).mp ((heq M (Fin.snoc v 0) S).mp (h 0)).2⟩
    · rintro ⟨h, ha⟩ x
      exact (heq M (Fin.snoc v x) S).mpr
        ⟨h x, (holds_liftVar α v x S).mpr ha⟩

theorem exists_isHier_and_sigma0.{u} {b : Bool} {n m k : ℕ} {φ : L2Formula m k}
    (hφ : IsHier b n φ) (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, IsHier b n ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ φ.Holds v S ∧ α.Holds v S := by
  induction n generalizing b m k with
  | zero =>
    exact ⟨φ.and α, hφ.and hα, fun _ _ v S ↦ holds_and φ α v S⟩
  | succ n ih =>
    cases b with
    | true =>
      exact exClosure_and_sigma0 (fun h β hβ ↦ ih (b := false) h β hβ) hφ α hα
    | false =>
      exact allClosure_and_sigma0 (fun h β hβ ↦ ih (b := true) h β hβ) hφ α hα

theorem exists_isSigma_and_sigma0.{u} {n m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma n) (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ φ.Holds v S ∧ α.Holds v S :=
  exists_isHier_and_sigma0 hφ α hα

theorem exists_isPi_and_sigma0.{u} {n m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsPi n) (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ φ.Holds v S ∧ α.Holds v S :=
  exists_isHier_and_sigma0 hφ α hα

theorem exists_isHier_imp_sigma0.{u} {b : Bool} {n m k : ℕ} {φ : L2Formula m k}
    (hφ : IsHier b n φ) (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, IsHier b n ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ (α.Holds v S → φ.Holds v S) := by
  obtain ⟨φ', hφ', hneg⟩ := exists_isHier_not.{u} hφ
  obtain ⟨χ, hχ, hand⟩ := exists_isHier_and_sigma0.{u} hφ' α hα
  obtain ⟨ψ, hψ, hψneg⟩ := exists_isHier_not.{u} hχ
  refine ⟨ψ, by simpa using hψ, fun M _ v S ↦ ?_⟩
  rw [hψneg M v S, hand M v S, hneg M v S]
  tauto

theorem exists_isSigma_imp_sigma0.{u} {n m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma n) (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ (α.Holds v S → φ.Holds v S) :=
  exists_isHier_imp_sigma0 hφ α hα

theorem exists_isPi_imp_sigma0.{u} {n m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsPi n) (α : L2Formula m k) (hα : α.IsSigma0) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ (α.Holds v S → φ.Holds v S) :=
  exists_isHier_imp_sigma0 hφ α hα

private theorem exClosure_mono {P Q : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hPQ : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ → Q φ)
    {m k : ℕ} {φ : L2Formula m k} (hφ : IsExClosure P φ) :
    IsExClosure Q φ := by
  induction hφ with
  | base h => exact .base (hPQ h)
  | ex _ ih => exact .ex ih

private theorem allClosure_mono {P Q : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hPQ : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ → Q φ)
    {m k : ℕ} {φ : L2Formula m k} (hφ : IsAllClosure P φ) :
    IsAllClosure Q φ := by
  induction hφ with
  | base h => exact .base (hPQ h)
  | all _ ih => exact .all ih

theorem isHier_succ {b : Bool} {n m k : ℕ} {φ : L2Formula m k}
    (hφ : IsHier b n φ) : IsHier b (n + 1) φ := by
  induction n generalizing b m k with
  | zero => exact IsHier.of_isSigma0 hφ
  | succ n ih =>
    cases b with
    | true => exact exClosure_mono (fun h ↦ ih (b := false) h) hφ
    | false => exact allClosure_mono (fun h ↦ ih (b := true) h) hφ

theorem isHier_mono {b : Bool} {n n' m k : ℕ} {φ : L2Formula m k}
    (h : n ≤ n') (hφ : IsHier b n φ) : IsHier b n' φ := by
  induction h with
  | refl => exact hφ
  | step _ ih => exact isHier_succ ih

theorem isSigma_mono {n n' m k : ℕ} {φ : L2Formula m k}
    (h : n ≤ n') (hφ : φ.IsSigma n) : φ.IsSigma n' :=
  isHier_mono h hφ

theorem isPi_mono {n n' m k : ℕ} {φ : L2Formula m k}
    (h : n ≤ n') (hφ : φ.IsPi n) : φ.IsPi n' :=
  isHier_mono h hφ

theorem ModelsFirstOrderISigma.mono {n n' : ℕ} {M : Type*} [ExpArith M]
    (hI : ModelsFirstOrderISigma n' M) (h : n ≤ n') :
    ModelsFirstOrderISigma n M :=
  fun φ hφ v h0 hs x ↦ hI φ (isSigma_mono h hφ) v h0 hs x

end Pigeonhole_Principle
