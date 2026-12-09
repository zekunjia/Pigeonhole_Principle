module

public import Pigeonhole_Principle.GroundGraphSystem

@[expose] public section

namespace Pigeonhole_Principle.GroundGraphSystem

open ExpArith GroundInjection

universe u

variable {n k : ℕ} {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}

theorem map_mem_iff (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (he : IsSigmaElementary k e) (d : M) (x : N) :
    ((graphSystem γ hγ hM0 d).map he).Mem x ↔ x < 2 * e d := by
  have hfull := (he.fullIntervalCode_iff hM0 hN0 (2 * d)
    (graphSystem γ hγ hM0 d).code).mp (full_domain γ hγ hM0 d)
  have htwo : e (2 : M) = (2 : N) := he.map_natCast 2
  have hbound : e (2 * d) = 2 * e d := by rw [he.map_mul, htwo]
  constructor
  · intro hx
    simpa only [WitnessSystem.map_bound, graphSystem, hbound] using hx.1
  · intro hx
    have hx' : x < e (2 * d) := hbound.symm ▸ hx
    exact ⟨hx', hfull.2 x hx'⟩

theorem map_rel_iff (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (he : IsSigmaElementary k e) (d : M) (x q : N) :
    ((graphSystem γ hγ hM0 d).map he).Rel x q ↔
      mUnpair1 q < e d ∧ FOHolds γ ![e d, x, mUnpair1 q, mUnpair2 q] := by
  have hv : Fin.snoc (Fin.snoc (e ∘ ![d]) x) q = ![e d, x, q] := by
    ext i; fin_cases i <;> rfl
  change FOHolds (graphWitnessFormula γ hγ) (Fin.snoc (Fin.snoc (e ∘ ![d]) x) q) ↔ _
  rw [hv]
  exact graphWitnessFormula_iff γ hγ hN0 (e d) x q

theorem new_missing_witness (γ : FOFormula 4) (hγ : γ.IsPi (n + 1))
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (hM0 : ModelsISigma 0 M ∅) (he : IsSigmaElementary (n + 2) e)
    (hW : ModelsWPHP (n + 2) N) {d : M} (hd : 0 < d)
    (hG : IsInjectionInto (MatrixGraph γ d) d) :
    ∃ x : N, x < 2 * e d ∧
      (∀ q : N, ¬ (mUnpair1 q < e d ∧
        FOHolds γ ![e d, x, mUnpair1 q, mUnpair2 q])) ∧ x ∉ Set.range e := by
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  obtain ⟨x, hx, hn, hnew⟩ := exists_new_element_without_witness_of_not_half_concentrated hM hN he hW
    (graphSystem γ hγ hM0 d) (total γ hγ hM0 hG)
    (not_halfConcentrated γ hγ hM hM0 hd hG)
  exact ⟨x, (map_mem_iff γ hγ hM0 hN0 he d x).mp hx,
    fun q hq ↦ hn q ((map_rel_iff γ hγ hM0 hN0 he d x q).mpr hq), hnew⟩

theorem not_total_map (γ : FOFormula 4) (hγ : γ.IsPi (n + 1))
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (hM0 : ModelsISigma 0 M ∅) (he : IsSigmaElementary (n + 2) e)
    (hW : ModelsWPHP (n + 2) N) {d : M} (hd : 0 < d)
    (hG : IsInjectionInto (MatrixGraph γ d) d) :
    ¬ ((graphSystem γ hγ hM0 d).map he).Total :=
  not_total_in_extension_of_not_half_concentrated hM hN he hW (graphSystem γ hγ hM0 d)
    (not_halfConcentrated γ hγ hM hM0 hd hG)

end Pigeonhole_Principle.GroundGraphSystem
