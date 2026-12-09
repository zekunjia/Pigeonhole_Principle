module

public import Pigeonhole_Principle.GroupedCylinderBounds
public import Pigeonhole_Principle.FilteredStringLists
public import Pigeonhole_Principle.DefinableCardinality

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

theorem groupCover_card_of_same_length (hI0 : ModelsISigma 0 M ∅)
    {K c k L e A H l : M} {owner : M → M}
    (hlist : IsPrefixFreeList K c k) (hL : ListLengthBound K c k L)
    (hA : IsGroupCoverMask K c k L owner e A)
    (hH : ∀ j < k, bitM H j = 1 ↔ owner j = e)
    (hlen : ∀ j < k, owner j = e → length (seqAt K c j) = l) :
    cardMask (exp2 L) A = cardMask k H * exp2 (subM L l) := by
  obtain ⟨s, _hs, c', hfree, hentry, _hinc, hcover⟩ :=
    exists_filtered_prefixFree_list hI0 hlist H
  have hL' : ListLengthBound K c' (cardMask k H) L := by
    intro j hj
    rw [(hentry j hj).2.2]
    exact hL _ (hentry j hj).1
  have hlen' (j : M) (hj : j < cardMask k H) : length (seqAt K c' j) = l := by
    rw [(hentry j hj).2.2]
    exact hlen _ (hentry j hj).1 ((hH _ (hentry j hj).1).mp (hentry j hj).2.1)
  have hA' : IsListCoverMask K c' (cardMask k H) L A := by
    refine ⟨hA.1, fun u hu ↦ (hA.2 u hu).trans ?_⟩
    constructor
    · rintro ⟨j, hj, hje, hp⟩
      obtain ⟨a, ha, hea⟩ := hcover j hj ((hH j hj).mpr hje)
      refine ⟨a, ha, ?_⟩
      rw [(hentry a ha).2.2, hea]
      exact hp
    · rintro ⟨a, ha, hp⟩
      refine ⟨seqAt k s a, (hentry a ha).1,
        (hH _ (hentry a ha).1).mp (hentry a ha).2.1, ?_⟩
      rwa [← (hentry a ha).2.2]
  obtain ⟨F, hF, hsF⟩ := exists_dyadicList_sum hI0 K c' (cardMask k H) L
  rw [listCover_card_eq_sum hI0 hfree hL' hA' hF hsF]
  exact IsInternalSum.congr hI0 (F := F) (G := fun x ↦ x * exp2 (subM L l))
    hF ((Delta0Function.var 0).mul (.const _)) hsF
    (IsInternalSum.constant (cardMask k H) (exp2 (subM L l)))
    (fun j hj ↦ by rw [hlen' j hj]) _ le_rfl

theorem sameLength_group_budget (hI0 : ModelsISigma 0 M ∅)
    (K c k L e j A : M) (owner label : M → M)
    (howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)))
    (hlabel : Delta0Function (fun v : Fin 1 → M ↦ label (v 0)))
    (hlist : IsPrefixFreeList K c k) (hL : ListLengthBound K c k L)
    (hA : IsGroupCoverMask K c k L owner e A)
    (hlen : ∀ h < k, owner h = e → length (seqAt K c h) = 2 * j + 1)
    (hlabel_bound : ∀ h < k, owner h = e → label h < exp2 j)
    (hlabel_inj : ∀ h < k, owner h = e → ∀ h' < k, owner h' = e →
      label h = label h' → h = h') :
    exp2 (j + 1) * cardMask (exp2 L) A ≤ exp2 L := by
  obtain ⟨H, _hHb, hH⟩ := (howner.eq (.const e)).exists_bitmask hI0 k
  have hcard := groupCover_card_of_same_length hI0 hlist hL hA hH hlen
  by_cases hzero : cardMask k H = 0
  · rw [hcard, hzero, zero_mul, mul_zero]
    exact zero_le
  · have hn : 0 < cardMask k H := lt_of_le_of_ne zero_le (Ne.symm hzero)
    obtain ⟨h, hh, hHh, _hmin⟩ := exists_least_bit hI0 k H hn
    have hlenL : 2 * j + 1 ≤ L := by
      rw [← hlen h hh ((hH h hh).mp hHh)]
      exact hL h hh
    obtain ⟨D, _hD, hcD, hDfull⟩ := exists_full_mask hI0 (exp2 j)
    have hcount : cardMask k H ≤ exp2 j := by
      rw [← hcD]
      exact cardMask_le_of_definable_injection hI0 k H (exp2 j) D label hlabel
        (fun h hh hHh ↦ hlabel_bound h hh ((hH h hh).mp hHh))
        (fun h hh hHh ↦ hDfull _ (hlabel_bound h hh ((hH h hh).mp hHh)))
        (fun h hh hHh h' hh' hHh' ↦
          hlabel_inj h hh ((hH h hh).mp hHh) h' hh' ((hH h' hh').mp hHh'))
    rw [hcard]
    calc
      exp2 (j + 1) * (cardMask k H * exp2 (subM L (2 * j + 1))) ≤
          exp2 (j + 1) * (exp2 j * exp2 (subM L (2 * j + 1))) := by
            gcongr
      _ = exp2 ((j + 1) + j) * exp2 (subM L (2 * j + 1)) := by
        rw [exp2_add (j + 1) j]
        exact (mul_assoc _ _ _).symm
      _ = exp2 (2 * j + 1) * exp2 (subM L (2 * j + 1)) := by congr 2; ring
      _ = exp2 L := by rw [← exp2_add, add_subM_cancel hlenL]

end Pigeonhole_Principle.BinaryString
