module

public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_uniform_isSigma_boundedAll_lt {n m : ℕ}
    (b : L2Term m) {φ : FOFormula (m + 1)} (hφ : φ.IsSigma n) :
    ∃ ψ : FOFormula m, ψ.IsSigma n ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M)
        (v : Fin m → M),
        FOHolds ψ v ↔ ∀ t < b.eval v, FOHolds φ (Fin.snoc v t) := by
  cases n with
  | zero =>
    exact ⟨.bdAllLt b φ, .bdAllLt b hφ, fun _ _ _ v ↦
      L2Formula.holds_bdAllLt v _ b φ⟩
  | succ n =>
    obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
    let ren : Fin (m + 2) → Fin (m + 4) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))
    let lookup : FOFormula (m + 4) := seqAtEqFormula
      (.var (Fin.last m).castSucc.castSucc.castSucc)
      (.var (Fin.last (m + 1)).castSucc.castSucc)
      (.var (Fin.last (m + 2)).castSucc) (.var (Fin.last (m + 3)))
    obtain ⟨ψ₀, hψ₀, hψ₀iff⟩ := exists_isPi_imp_sigma0.{u} (hθ.renameVars ren)
      lookup (isSigma0_seqAtEqFormula _ _ _ _)
    obtain ⟨ψ₁, hψ₁, hψ₁iff⟩ := exists_uniform_isPi_boundedAll_lt.{u}
      (.exp2 (.var (Fin.last m).castSucc.castSucc)) hψ₀
    obtain ⟨ψ₂, hψ₂, hψ₂iff⟩ := exists_uniform_isPi_boundedAll_lt.{u}
      (b.rename (Fin.castAdd 2)) hψ₁
    refine ⟨ψ₂.ex.ex, (L2Formula.IsSigma.of_isPi hψ₂).ex.ex, ?_⟩
    intro M _ hI v
    have hIS : ModelsISigma (n + 1) M ∅ := (modelsFirstOrderISigma_iff _ M).mp hI
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
    change ψ₂.ex.ex.Holds v (emptySetAssignment M) ↔ _
    simp only [L2Formula.holds_ex]
    simp_rw [hψ₂iff M, hψ₁iff M, hψ₀iff M]
    simp only [lookup, holds_seqAtEqFormula_iff hI0, L2Formula.holds_renameVars,
      L2Term.eval_exp2, L2Term.eval_var, L2Term.eval_rename,
      Fin.snoc_last, Fin.snoc_castSucc]
    have henv (K c : M) : Fin.snoc (Fin.snoc v K) c ∘ Fin.castAdd 2 = v := by
      funext i
      change (Fin.snoc (Fin.snoc v K) c : Fin (m + 2) → M) i.castSucc.castSucc = v i
      simp only [Fin.snoc_castSucc]
    have hvec (K c t y : M) :
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v K) c) t) y ∘ ren =
          Fin.snoc (Fin.snoc v t) y := by
      ext i
      cases i using Fin.lastCases with
      | last => simp [ren]
      | cast i => cases i using Fin.lastCases <;> simp [ren]
    simp only [henv, hvec]
    constructor
    · rintro ⟨K, c, hrow⟩ t ht
      exact (hθiff M hI0 (Fin.snoc v t) (emptySetAssignment M)).mpr
        ⟨seqAt K c t, hrow t ht (seqAt K c t) (seqAt_lt hI0 K c t) rfl⟩
    · intro h
      obtain ⟨K, c, A, _, hbits, hrow⟩ := exists_bitmask_and_witnesses_of_pi
        hIS θ hθ v (emptySetAssignment M) (fun j ↦ j.elim0) (b.eval v)
      refine ⟨K, c, fun t ht y _hy hlookup ↦ ?_⟩
      have hpossible := (hθiff M hI0 (Fin.snoc v t) (emptySetAssignment M)).mp (h t ht)
      have hbit := (hbits t ht).mpr hpossible
      rw [← hlookup]
      exact hrow t ht hbit

theorem exists_uniform_isPi_boundedEx_lt {n m : ℕ}
    (b : L2Term m) {φ : FOFormula (m + 1)} (hφ : φ.IsPi n) :
    ∃ ψ : FOFormula m, ψ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma n M)
        (v : Fin m → M),
        FOHolds ψ v ↔ ∃ t < b.eval v, FOHolds φ (Fin.snoc v t) := by
  obtain ⟨χ, hχ, hχiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} hφ
  obtain ⟨η, hη, hηiff⟩ := exists_uniform_isSigma_boundedAll_lt.{u} b hχ
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{u} hη
  refine ⟨ψ, hψ, fun M _ hI v ↦ ?_⟩
  change ψ.Holds v (emptySetAssignment M) ↔ _
  rw [hψiff M v (emptySetAssignment M)]
  change (¬ FOHolds η v) ↔ _
  rw [hηiff M hI v]
  simp only [FOHolds, hχiff M, not_forall, not_not, exists_prop]

end Pigeonhole_Principle
