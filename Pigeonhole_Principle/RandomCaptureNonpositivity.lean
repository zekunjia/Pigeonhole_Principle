module

public import Pigeonhole_Principle.RandomPositiveTreeSmallness
public import Pigeonhole_Principle.UniversalCapturedPrefixes
public import Pigeonhole_Principle.OracleEmptyInterpretation

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem not_positiveTree_universal_captured
    (hI : ModelsFirstOrderISigma 1 M)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {F : M → M} {root c L Q : M}
    (hc : ∀ n : ℕ, (n : M) < c) (hN : ∀ j, 0 < N j)
    (π : M → M) (hπ : ∀ z < exp2 L, π z = z)
    (hE : ∀ j x z, z < I j → bitM (E j x) z = 1 → π z = π x) :
    ¬ PositiveTree (d + 1) (Fin.cons (exp2 L) I) (Fin.cons (exp2 L) N)
      (Fin.cons (c + 1) S) (Fin.cons F E) root
      {z | π z < exp2 L ∧
        Certificate.Captured (Certificate.universalIndex.eval Fin.elim0) ∅ c Q L (π z)} := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨C, _hC, hCs, hCb⟩ := Certificate.exists_universalCaptureMask_and_bound
    (oracleISigma_empty_of_firstOrder hI) c Q L
  refine not_positiveTree_of_dyadic_projection hI0 hc (exp2_pos L) hN π hπ hE
    (C := C) ?_ hCb
  intro z hz
  exact (hCs (π z) hz.1).mpr hz.2

end Pigeonhole_Principle.RandomBlock
