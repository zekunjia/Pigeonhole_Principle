module

public import Pigeonhole_Principle.CodedPrefixSubcoverLabels
public import Pigeonhole_Principle.UniversalCertificateVerification

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

theorem universal_finite_cover_bound (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) (i B C Q L U : M) (hQ : 0 < Q) (hBL : B ≤ L)
    (hC : ∀ j < B, bitM C j = 1 → Valid (mUnpair1 j) ∧
      witnessBound (mUnpair2 j) < Q ∧
      ∀ v < Q, UniversalMatrix Z i (mUnpair1 j) (mUnpair2 j) v)
    (hU : ∀ u < exp2 L, bitM U u = 1 →
      ∃ j < B, bitM C j = 1 ∧ Prefix (mUnpair1 j) (mk L u)) :
    exp2 (i + 1) * cardMask (exp2 L) U ≤ exp2 L := by
  obtain ⟨c, w, k, hfree, _hw, hpass, hentries, hcover⟩ :=
    exists_labeled_prefixFree_subcover hI0 (B := B) (C := C)
      (P := fun σ z ↦ witnessBound z < Q ∧ ∀ v < Q, UniversalMatrix Z i σ z v) hC
  have hK := universal_finite_verification hI0 Z i B c B w k Q hfree hQ
    (fun h hh ↦ (hpass h hh).1) (fun h hh ↦ (hpass h hh).2)
  have hL : ListLengthBound B c k L := fun h hh ↦
    le_trans (mUnpair1_le hI0 _) (le_trans (hentries h hh).le hBL)
  obtain ⟨A, hA⟩ := exists_listCoverMask hI0 B c k L
  have hsub : ∀ u < exp2 L, bitM U u = 1 → bitM A u = 1 := by
    intro u hu hUu
    obtain ⟨j, hj, hCj, hpre⟩ := hU u hu hUu
    obtain ⟨h, hh, hp⟩ := hcover j hj hCj
    exact (hA.2 u hu).mpr ⟨h, hh, hp.trans hpre⟩
  have hcard : cardMask (exp2 L) U ≤ cardMask (exp2 L) A := by
    apply cardMask_le_of_bits_le hI0
    intro u hu
    rcases bitM_eq_zero_or_one hI0 U u with h0 | h1
    · rw [h0]
      exact zero_le
    · rw [h1, hsub u hu h1]
  exact le_trans (mul_le_mul_of_nonneg_left hcard zero_le) (hK L hL A hA)

end Pigeonhole_Principle.Certificate
