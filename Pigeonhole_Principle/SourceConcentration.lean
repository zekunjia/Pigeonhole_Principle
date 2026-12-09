module

public import Pigeonhole_Principle.SourceConcentrationBounds
public import Pigeonhole_Principle.BinaryCutAveraging

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

variable {M : Type*} [ExpArith M] {n : ℕ}

theorem halfConcentrated (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) (s d : M)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    (system γ hγ hI0 s d).HalfConcentrated := by
  intro μ hpos
  let u : M → M := fun p ↦ mUnpair1 (mUnpair1 p)
  let v : M → M := fun p ↦ mUnpair2 (mUnpair1 p)
  have hu : Delta0Function (fun q : Fin 1 → M ↦ u (q 0)) :=
    .unpairLeft hI0 (.unpairLeft hI0 (.var 0))
  have hv : Delta0Function (fun q : Fin 1 → M ↦ v (q 0)) :=
    .unpairRight hI0 (.unpairLeft hI0 (.var 0))
  have hends : ∀ p < μ.copyBound, bitM μ.copies p = 1 →
      u p < s ∧ v p < s ∧ u p ≠ v p := by
    intro p hp hcopy
    obtain ⟨huv, hvs⟩ := copy_endpoints γ hγ hI0 s d μ hp hcopy
    exact ⟨lt_trans huv hvs, hvs, ne_of_lt huv⟩
  obtain ⟨j, hj, A, _hAbound, hA, hsmall⟩ :=
    BinaryCut.exists_strict_cut hI0 s μ.copyBound μ.copies u v hu hv hends hpos
  obtain ⟨W, E, hE, hle⟩ := remaining_below_cut γ hγ hI hI0 s d hG μ hj hA
  exact ⟨W, E, hE, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle zero_le) hsmall⟩

theorem concentrated (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) (s d : M)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    (system γ hγ hI0 s d).Concentrated :=
  (halfConcentrated γ hγ hI hI0 s d hG).concentrated hI0

theorem rowConcentrated (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) (s d : M)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    (system γ hγ hI0 s d).RowConcentrated :=
  (concentrated γ hγ hI hI0 s d hG).rowConcentrated hI

end Pigeonhole_Principle.SourcePartition
