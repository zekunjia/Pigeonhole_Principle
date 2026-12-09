module

public import Pigeonhole_Principle.CofinalHullWitnessBounds
public import Pigeonhole_Principle.EndExtensionElementarity
public import Pigeonhole_Principle.EndExtensionCollection

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}

namespace CofinalHull

variable (he : IsFirstOrderElementary e)

theorem modelsISigma_zero (hN0 : ModelsISigma 0 N ∅) :
    ModelsISigma 0 (CofinalHull (he.sigma 0)) ∅ :=
  (modelsFirstOrderISigma_iff 0 _).mp
    (modelsFirstOrderISigma_of_initial_elementary
      ((modelsFirstOrderISigma_iff 0 N).mpr hN0)
      (val_isSigmaElementary_zero (he.sigma 0))
      (fun _ _ hy ↦ initial (he.sigma 0) hy))

theorem val_isSigmaElementary {s : ℕ}
    (hM : ModelsFirstOrderISigma s M) (hN0 : ModelsISigma 0 N ∅) :
    IsSigmaElementary s (val (he.sigma 0)) := by
  have hK0 : ModelsISigma 0 (CofinalHull (he.sigma 0)) ∅ := modelsISigma_zero he hN0
  suffices h : ∀ r : ℕ, r ≤ s → IsSigmaElementary r (val (he.sigma 0)) from
    fun {p} φ hφ v ↦ h s le_rfl φ hφ v
  intro r
  induction r with
  | zero =>
    intro _
    exact val_isSigmaElementary_zero (he.sigma 0)
  | succ r ih =>
    intro hrs
    apply isSigmaElementary_succ_of_piWitnesses hK0 hN0
      (ih ((Nat.le_succ r).trans hrs))
    intro p θ hθ v hex
    exact exists_witness he (hM.mono hrs) hN0 θ hθ v hex

theorem modelsFirstOrderISigma {s : ℕ}
    (hM : ModelsFirstOrderISigma s M) (hN : ModelsFirstOrderISigma s N) :
    ModelsFirstOrderISigma s (CofinalHull (he.sigma 0)) :=
  modelsFirstOrderISigma_of_initial_elementary hN
    (val_isSigmaElementary he hM ((modelsFirstOrderISigma_iff 0 N).mp hN.zero))
    (fun _ _ hy ↦ initial (he.sigma 0) hy)

theorem embed_isSigmaElementary {s : ℕ}
    (hM : ModelsFirstOrderISigma s M) (hN0 : ModelsISigma 0 N ∅) :
    IsSigmaElementary (s + 1) (embed (he.sigma 0)) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hK0 : ModelsISigma 0 (CofinalHull (he.sigma 0)) ∅ := modelsISigma_zero he hN0
  apply isSigmaElementary_of_composite hM0 hK0 hN0
    (embed (he.sigma 0)) (val (he.sigma 0)) (val_isSigmaElementary he hM hN0)
  exact he.sigma (s + 1)

theorem modelsFirstOrderBSigma {s : ℕ}
    (hM : ModelsFirstOrderISigma s M) (hN : ModelsFirstOrderISigma s N)
    (c : N) (hc : ∀ x : M, e x < c) :
    ModelsFirstOrderBSigma (s + 1) (CofinalHull (he.sigma 0)) :=
  modelsFirstOrderBSigma_of_proper_initial_elementary hN
    (val_isSigmaElementary he hM ((modelsFirstOrderISigma_iff 0 N).mp hN.zero))
    (fun _ _ hy ↦ initial (he.sigma 0) hy) c (lt_upper (he.sigma 0) hc)

end CofinalHull

end Pigeonhole_Principle
