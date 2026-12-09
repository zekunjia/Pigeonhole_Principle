module

public import Pigeonhole_Principle.BinaryCylinderSums

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

theorem scaled_dyadic_term {L L' t : M} (ht : t ≤ L) (ht' : t ≤ L') :
    exp2 L' * exp2 (subM L t) = exp2 L * exp2 (subM L' t) := by
  have hs : L' + subM L t = L + subM L' t := by
    exact add_right_cancel (show (L' + subM L t) + t = (L + subM L' t) + t from by
      rw [add_assoc, subM_add_cancel ht, add_assoc, subM_add_cancel ht']
      exact add_comm _ _)
  rw [← exp2_add, ← exp2_add, hs]

theorem listCover_scaled_card (hI0 : ModelsISigma 0 M ∅)
    {K c k L L' A A' : M} (hlist : IsPrefixFreeList K c k)
    (hL : ListLengthBound K c k L) (hL' : ListLengthBound K c k L')
    (hA : IsListCoverMask K c k L A) (hA' : IsListCoverMask K c k L' A') :
    exp2 L' * cardMask (exp2 L) A = exp2 L * cardMask (exp2 L') A' := by
  obtain ⟨F, hF, hsF⟩ := exists_dyadicList_sum hI0 K c k L
  obtain ⟨F', hF', hsF'⟩ := exists_dyadicList_sum hI0 K c k L'
  rw [listCover_card_eq_sum hI0 hlist hL hA hF hsF,
    listCover_card_eq_sum hI0 hlist hL' hA' hF' hsF']
  exact IsInternalSum.congr hI0 (F := fun x ↦ exp2 L' * F x)
    (G := fun x ↦ exp2 L * F' x) ((Delta0Function.const (exp2 L')).mul hF)
    ((Delta0Function.const (exp2 L)).mul hF') (hsF.mul_left (exp2 L'))
    (hsF'.mul_left (exp2 L))
    (fun j hj ↦ scaled_dyadic_term (hL j hj) (hL' j hj)) k le_rfl

theorem kraftBound_iff_at_level (hI0 : ModelsISigma 0 M ∅)
    {i K c k L A : M} (hlist : IsPrefixFreeList K c k)
    (hL : ListLengthBound K c k L) (hA : IsListCoverMask K c k L A) :
    KraftBound i K c k ↔ exp2 i * cardMask (exp2 L) A ≤ exp2 L := by
  constructor
  · exact fun hK ↦ hK L hL A hA
  · intro hbound L' hL' A' hA'
    have heq := listCover_scaled_card hI0 hlist hL hL' hA hA'
    apply (mul_le_mul_iff_right₀ (exp2_pos L)).mp
    calc
      exp2 L * (exp2 i * cardMask (exp2 L') A') =
          exp2 i * (exp2 L * cardMask (exp2 L') A') := by ring
      _ = exp2 i * (exp2 L' * cardMask (exp2 L) A) := by rw [← heq]
      _ = exp2 L' * (exp2 i * cardMask (exp2 L) A) := by ring
      _ ≤ exp2 L' * exp2 L := mul_le_mul_of_nonneg_left hbound zero_le
      _ = exp2 L * exp2 L' := mul_comm _ _

end Pigeonhole_Principle.BinaryString
