module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/WeakArithmetic.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptations: quantifier contraction is generalized to arbitrary hierarchy
levels, with a single formula uniform across arithmetic models.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.HigherComprehension

@[expose] public section

namespace Pigeonhole_Principle

universe u

theorem exists_uniform_isPi_boundedAll_le {n m k : ℕ}
    (b : L2Term m) {φ : L2Formula (m + 1) k} (hφ : φ.IsPi n) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ∀ x ≤ b.eval v, φ.Holds (Fin.snoc v x) S := by
  cases n with
  | zero =>
    exact ⟨.bdAllLe b φ, L2Formula.IsSigma0.bdAllLe b hφ,
      fun _ _ v S ↦ L2Formula.holds_bdAllLe v S b φ⟩
  | succ n =>
    let α : L2Formula (m + 1) k := .le (.var (Fin.last m)) b.lift
    obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_imp_sigma0.{u} hφ α (.le _ _)
    refine ⟨χ.all, hχ.all, fun M _ v S ↦ ?_⟩
    rw [L2Formula.holds_all]
    refine forall_congr' fun x ↦ ?_
    rw [hχiff M]
    simp [α]

theorem exists_uniform_isPi_boundedAll_lt {n m k : ℕ}
    (b : L2Term m) {φ : L2Formula (m + 1) k} (hφ : φ.IsPi n) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin m → M) (S : Fin k → Set M),
        ψ.Holds v S ↔ ∀ x < b.eval v, φ.Holds (Fin.snoc v x) S := by
  cases n with
  | zero =>
    exact ⟨.bdAllLt b φ, L2Formula.IsSigma0.bdAllLt b hφ,
      fun _ _ v S ↦ L2Formula.holds_bdAllLt v S b φ⟩
  | succ n =>
    let α : L2Formula (m + 1) k := .lt (.var (Fin.last m)) b.lift
    obtain ⟨χ, hχ, hχiff⟩ := exists_isPi_imp_sigma0.{u} hφ α (.lt _ _)
    refine ⟨χ.all, hχ.all, fun M _ v S ↦ ?_⟩
    rw [L2Formula.holds_all]
    refine forall_congr' fun x ↦ ?_
    rw [hχiff M]
    simp [α]

theorem exists_uniform_single_ex_of_sigma_succ {n : ℕ} :
    ∀ {m k : ℕ} {φ : L2Formula m k}, φ.IsSigma (n + 1) →
      ∃ θ : L2Formula (m + 1) k, θ.IsPi n ∧
        ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
          (v : Fin m → M) (S : Fin k → Set M),
          φ.Holds v S ↔ ∃ p : M, θ.Holds (Fin.snoc v p) S := by
  intro m k φ hφ
  induction hφ with
  | @base m k φ hφ =>
    exact ⟨φ.liftVar, L2Formula.IsPi.liftVar hφ, fun _ _ _ v S ↦ by
      simp only [L2Formula.holds_liftVar]
      exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩
  | @ex m k φ _ ih =>
    obtain ⟨θ, hθ, hθiff⟩ := ih
    let ρ : Fin (m + 2) → Fin (m + 3) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc)
        (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))
    let pairGuard : L2Formula (m + 3) k :=
      ExpArith.mPairEqFormula (.var (Fin.last (m + 1)).castSucc)
        (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc)
    obtain ⟨ψ₀, hψ₀, hψ₀iff⟩ := exists_isPi_imp_sigma0.{u}
      (hθ.renameVars ρ) pairGuard (ExpArith.isSigma0_mPairEqFormula _ _ _)
    obtain ⟨ψ₁, hψ₁, hψ₁iff⟩ := exists_uniform_isPi_boundedAll_le.{u}
      (.var (Fin.last m).castSucc) hψ₀
    obtain ⟨ψ₂, hψ₂, hψ₂iff⟩ := exists_uniform_isPi_boundedAll_le.{u}
      (.var (Fin.last m)) hψ₁
    refine ⟨ψ₂, hψ₂, fun M _ hI0 v S ↦ ?_⟩
    rw [L2Formula.holds_ex]
    simp_rw [hθiff M hI0, hψ₂iff M, hψ₁iff M, hψ₀iff M]
    simp only [pairGuard,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars,
      L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
    have hvec : ∀ p x y : M,
        (Fin.snoc (Fin.snoc (Fin.snoc v p) x) y ∘ ρ) =
          Fin.snoc (Fin.snoc v x) y := fun p x y ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    simp only [hvec]
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨ExpArith.mPair x y, fun x' _ y' _ heq ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 heq
      exact hxy
    · rintro ⟨p, hp⟩
      obtain ⟨x, y, hx, hy, hpair⟩ := ExpArith.exists_mPair_eq hI0 p
      exact ⟨x, y, hp x hx y hy hpair⟩

theorem exists_uniform_negative_matrix {n m : ℕ} (ρ : FOFormula m)
    (hρ : ρ.IsPi (n + 1)) :
    ∃ α : FOFormula (m + 1), α.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin m → M),
        (¬ FOHolds ρ v) ↔ ∃ t : M, FOHolds α (Fin.snoc v t) := by
  obtain ⟨σ, hσ, hσiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} hρ
  obtain ⟨α, hα, hαiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hσ
  refine ⟨α, hα, fun M _ hI0 v ↦ ?_⟩
  exact (hσiff M v (emptySetAssignment M)).symm.trans
    (hαiff M hI0 v (emptySetAssignment M))

end Pigeonhole_Principle
