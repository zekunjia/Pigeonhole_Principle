module

public import Pigeonhole_Principle.ElementaryEmbeddings
public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M K N : Type u} [ExpArith M] [ExpArith K] [ExpArith N]

theorem isSigmaElementary_succ_of_piWitnesses {r : ℕ} {e : M → N}
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (he : IsSigmaElementary r e)
    (hw : ∀ {p : ℕ} (θ : FOFormula (p + 1)), θ.IsPi r → ∀ v : Fin p → M,
      (∃ y : N, FOHolds θ (Fin.snoc (e ∘ v) y)) →
      ∃ y : M, FOHolds θ (Fin.snoc (e ∘ v) (e y))) :
    IsSigmaElementary (r + 1) e := by
  intro p φ hφ v
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  change φ.Holds v (emptySetAssignment M) ↔ φ.Holds (e ∘ v) (emptySetAssignment N)
  rw [hθiff M hM0 v (emptySetAssignment M),
    hθiff N hN0 (e ∘ v) (emptySetAssignment N)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e y, ?_⟩
    simpa only [Fin.comp_snoc] using (he.pi hθ (Fin.snoc v y)).mp hy
  · intro h
    obtain ⟨y, hy⟩ := hw θ hθ v h
    refine ⟨y, (he.pi hθ (Fin.snoc v y)).mpr ?_⟩
    simpa only [Fin.comp_snoc] using hy

theorem isSigmaElementary_of_composite {r : ℕ}
    (hM0 : ModelsISigma 0 M ∅) (hK0 : ModelsISigma 0 K ∅)
    (hN0 : ModelsISigma 0 N ∅) (e : M → K) (f : K → N)
    (hf : IsSigmaElementary r f) (hfe : IsSigmaElementary (r + 1) (f ∘ e)) :
    IsSigmaElementary (r + 1) e := by
  intro p φ hφ v
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (hθiff M hM0 v (emptySetAssignment M)).mp h
    have hθN := (hfe.pi_of_le (Nat.le_succ r) hθ (Fin.snoc v y)).mp hy
    apply (hθiff K hK0 (e ∘ v) (emptySetAssignment K)).mpr
    refine ⟨e y, (hf.pi hθ (Fin.snoc (e ∘ v) (e y))).mpr ?_⟩
    simpa only [Fin.comp_snoc, Function.comp_assoc, Function.comp_apply] using hθN
  · intro h
    obtain ⟨y, hy⟩ := (hθiff K hK0 (e ∘ v) (emptySetAssignment K)).mp h
    have hθN := (hf.pi hθ (Fin.snoc (e ∘ v) y)).mp hy
    apply (hfe.sigma hφ v).mpr
    apply (hθiff N hN0 ((f ∘ e) ∘ v) (emptySetAssignment N)).mpr
    refine ⟨f y, ?_⟩
    simpa only [Fin.comp_snoc, Function.comp_assoc] using hθN

end Pigeonhole_Principle
