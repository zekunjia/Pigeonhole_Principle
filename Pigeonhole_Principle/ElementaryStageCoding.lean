module

public import Pigeonhole_Principle.ElementaryEmbeddings

@[expose] public section

namespace Pigeonhole_Principle

universe u

open ExpArith

variable {M N : Type u} [ExpArith M] [ExpArith N]

namespace IsSigmaElementary

theorem boundedWitness_transfer {n p : ℕ} {e : M → N}
    (he : IsSigmaElementary (n + 1) e) (ρ : FOFormula (p + 2))
    (hρ : ρ.IsPi n) (v : Fin p → M) (x W : M) :
    (∃ z < W, FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
    (∃ z < e W, FOHolds ρ (Fin.snoc (Fin.snoc (e ∘ v) (e x)) z)) := by
  let σ : Fin (p + 2) → Fin (p + 3) :=
    Fin.snoc (fun j : Fin (p + 1) ↦ j.castSucc.castSucc) (Fin.last (p + 2))
  let α : FOFormula (p + 3) :=
    .lt (.var (Fin.last (p + 2))) (.var (Fin.last (p + 1)).castSucc)
  have hα : α.IsSigma0 := .lt _ _
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isPi_and_sigma0 (hρ.renameVars σ) α hα
  have hsem (Q : Type u) [ExpArith Q] (w : Fin p → Q) (a B : Q) :
      FOHolds ψ.ex (Fin.snoc (Fin.snoc w a) B) ↔
      ∃ z < B, FOHolds ρ (Fin.snoc (Fin.snoc w a) z) := by
    change ψ.ex.Holds _ (emptySetAssignment Q) ↔ _
    rw [L2Formula.holds_ex]
    apply exists_congr
    intro z
    rw [hψiff Q _ (emptySetAssignment Q), L2Formula.holds_renameVars]
    have henv : Fin.snoc (Fin.snoc (Fin.snoc w a) B) z ∘ σ =
        Fin.snoc (Fin.snoc w a) z := by
      funext j
      cases j using Fin.lastCases <;> simp [σ]
    rw [henv]
    simp only [α, L2Formula.holds_lt, L2Term.eval_var, Fin.snoc_last,
      Fin.snoc_castSucc]
    exact and_comm
  have h := he ψ.ex (.ex (.base hψ)) (Fin.snoc (Fin.snoc v x) W)
  rw [Fin.comp_snoc, Fin.comp_snoc] at h
  exact (hsem M v x W).symm.trans (h.trans (hsem N (e ∘ v) (e x) (e W)))

theorem codedComplement_transfer {k : ℕ} {e : M → N}
    (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (a A D E : M) :
    (∀ x < a, bitM E x = 1 ↔ bitM A x = 1 ∧ ¬ bitM D x = 1) ↔
    (∀ x < e a, bitM (e E) x = 1 ↔ bitM (e A) x = 1 ∧ ¬ bitM (e D) x = 1) := by
  let φ : FOFormula 4 := .bdAllLt (.var 0)
    ((bitMEqFormula (.var 3) (.var 4) .one).iff
      ((bitMEqFormula (.var 1) (.var 4) .one).and
        (bitMEqFormula (.var 2) (.var 4) .one).not))
  have hφ : φ.IsSigma0 := .bdAllLt _
    ((isSigma0_bitMEqFormula _ _ _).iff
      ((isSigma0_bitMEqFormula _ _ _).and (isSigma0_bitMEqFormula _ _ _).not))
  have hsem (Q : Type u) [ExpArith Q] (hQ0 : ModelsISigma 0 Q ∅)
      (b C F G : Q) : FOHolds φ ![b, C, F, G] ↔
      ∀ x < b, bitM G x = 1 ↔ bitM C x = 1 ∧ ¬ bitM F x = 1 := by
    simp [FOHolds, φ, L2Formula.holds_bdAllLt, holds_bitMEqFormula_iff hQ0]
  have h := he.delta0 hφ ![a, A, D, E]
  have henv : e ∘ ![a, A, D, E] = ![e a, e A, e D, e E] := by
    ext j
    fin_cases j <;> rfl
  rw [henv] at h
  exact (hsem M hM0 a A D E).symm.trans
    (h.trans (hsem N hN0 (e a) (e A) (e D) (e E)))

end IsSigmaElementary

end Pigeonhole_Principle
