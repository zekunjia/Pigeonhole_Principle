module

public import Pigeonhole_Principle.ProofCalculus

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

variable {M : Type*} [ExpArith M]

theorem holds_sentenceIn {m : ℕ} (φ : FOFormula 0) (v : Fin m → M) :
    FOHolds (sentenceIn φ) v ↔ FOHolds φ (Fin.elim0 : Fin 0 → M) := by
  simp only [sentenceIn, FOHolds, L2Formula.holds_renameVars]
  exact φ.holds_congr (fun i ↦ Fin.elim0 i) (fun _ ↦ rfl)

theorem Derivation.sound {T : Theory} (hT : ModelsTheory T M)
    {m : ℕ} {Γ : List (FOFormula m)} {φ : FOFormula m}
    (d : Derivation T Γ φ) (v : Fin m → M)
    (hΓ : ∀ ψ ∈ Γ, FOHolds ψ v) : FOHolds φ v := by
  induction d with
  | hypothesis h => exact hΓ _ h
  | theory h => exact (holds_sentenceIn _ v).mpr (hT _ h)
  | impIntro d ih =>
      intro hφ
      apply ih
      intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact hφ
      · exact hΓ ψ hψ
  | impElim d e ihd ihe => exact ihd v hΓ (ihe v hΓ)
  | classicalContradiction d ih =>
      by_contra hn
      apply ih v
      intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact hn
      · exact hΓ ψ hψ
  | allIntro d ih =>
      intro x
      apply ih (Fin.snoc v x)
      intro ψ hψ
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
      exact (L2Formula.holds_liftVar χ v x _).mpr (hΓ χ hχ)
  | allElim d t ih =>
      exact (L2Formula.holds_substLast t _ v _).mpr (ih v hΓ (t.eval v))
  | eqRefl t => rfl
  | eqSubst d e ihd ihe =>
      apply (L2Formula.holds_substLast _ _ v _).mpr
      have h := (L2Formula.holds_substLast _ _ v _).mp (ihe v hΓ)
      rwa [ihd v hΓ] at h

theorem Provable.sound {T : Theory} {φ : FOFormula 0}
    (d : Provable T φ) (hT : ModelsTheory T M) :
    FOHolds φ (Fin.elim0 : Fin 0 → M) := by
  obtain ⟨d⟩ := d
  exact d.sound hT Fin.elim0 (fun _ h ↦ (List.not_mem_nil h).elim)

theorem not_provable_of_countermodel {T : Theory} {φ : FOFormula 0}
    (hT : ModelsTheory T M) (hφ : ¬ FOHolds φ (Fin.elim0 : Fin 0 → M)) :
    ¬ Provable T φ := fun d ↦ hφ (d.sound hT)

theorem not_provesTheory_of_countermodel {T U : Theory}
    (hT : ModelsTheory T M) (hU : ¬ ModelsTheory U M) :
    ¬ ProvesTheory T U := by
  intro h
  apply hU
  intro φ hφ
  exact (h φ hφ).sound hT

theorem consistent_of_model {T : Theory} (hT : ModelsTheory T M) : Consistent T :=
  not_provable_of_countermodel hT (fun h ↦ h)

end Pigeonhole_Principle.FirstOrderProof
