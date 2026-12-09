module

public import Pigeonhole_Principle.UniversalProductTrees
public import Pigeonhole_Principle.RandomnessTestEquivalence

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem productTree_path_of_certificate (Z A B : Set M)
    (hI : ModelsOracleISigma 1 M (OracleSetJoin Z A))
    (hAB : Amenable (OracleSetJoin A B)) {i σ z : M}
    (hσ : PrefixSet σ B)
    (hc : Randomness.Cert (universalIndex.eval Fin.elim0) (OracleSetJoin Z A) i σ z) :
    BinaryTree.IsPath (ProductTree Z i σ z) (OracleSetJoin A B) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hmatrix := (universalIndex_spec (OracleSetJoin Z A) hI i σ z).mp hc
  refine ⟨hAB, fun η hη ↦ ⟨hη.1, Or.inl ⟨hσ.1, ?_, ?_⟩⟩⟩
  · intro x hx hxl
    apply bit_eq_of_one_iff hI0
    exact (hη.2 _ (odd_position_lt_length hI0 hx)).trans
      ((oracleSetJoin_odd A B x).trans (hσ.2 x hxl).symm)
  · intro v _hv hu
    have hcol : PrefixSet (column 0 η (halfLength η)) A := by
      simpa only [oracleEven_join] using
        column_even_prefixSet hI0 hη (double_halfLength_le hI0 η)
    apply (universalUse_spec hI0 Z A i σ z v _ hcol ?_).mpr (hmatrix v)
    simpa only [length_column hI0] using hu

theorem productTreeArray_path_of_certificate (Z A B : Set M)
    (hI : ModelsOracleISigma 1 M (OracleSetJoin Z A))
    (hAB : Amenable (OracleSetJoin A B)) {i σ z : M}
    (hσ : PrefixSet σ B)
    (hc : Randomness.Cert (universalIndex.eval Fin.elim0) (OracleSetJoin Z A) i σ z) :
    BinaryTree.IsPath (ProductTreeArray Z i (mPair σ z)) (OracleSetJoin A B) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  change BinaryTree.IsPath
    (ProductTree Z i (mUnpair1 (mPair σ z)) (mUnpair2 (mPair σ z))) (OracleSetJoin A B)
  rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact productTree_path_of_certificate Z A B hI hAB hσ hc

end Pigeonhole_Principle.Certificate
