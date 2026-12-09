module

public import Pigeonhole_Principle.CodedStringLists
public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_filtered_prefixFree_list (hI0 : ModelsISigma 0 M ∅)
    {K c k : M} (hlist : IsPrefixFreeList K c k) (H : M) :
    ∃ s < exp2 (k * cardMask k H), ∃ c' : M,
      IsPrefixFreeList K c' (cardMask k H) ∧
      (∀ j < cardMask k H, seqAt k s j < k ∧ bitM H (seqAt k s j) = 1 ∧
        seqAt K c' j = seqAt K c (seqAt k s j)) ∧
      (∀ i j : M, i < j → j < cardMask k H → seqAt k s i < seqAt k s j) ∧
      (∀ j < k, bitM H j = 1 → ∃ a < cardMask k H, seqAt k s a = j) := by
  obtain ⟨s, hs, hentry, hinc⟩ := exists_coded_enumeration hI0 k H (cardMask k H) le_rfl
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (seqAt k s (v 0))) :=
    .seq hI0 (.const K) (.const c) (.seq hI0 (.const k) (.const s) (.var 0))
  obtain ⟨c', hc', hcs⟩ := hf.exists_seq_code hI0 K (cardMask k H)
    (fun _ _ ↦ seqAt_lt hI0 _ _ _)
  have heq (j : M) (hj : j < cardMask k H) : seqAt K c' j = seqAt K c (seqAt k s j) :=
    hcs j hj
  have hinj (i : M) (hi : i < cardMask k H) (j : M) (hj : j < cardMask k H)
      (hne : i ≠ j) : seqAt k s i ≠ seqAt k s j := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hinc i j hlt hj).ne
    · exact (hinc j i hgt hi).ne.symm
  refine ⟨s, hs, c', ⟨⟨hc', ?_⟩, ?_⟩, ?_, hinc, ?_⟩
  · intro j hj
    rw [heq j hj]
    exact hlist.1.2 _ (hentry j hj).1
  · intro i hi j hj hne hp
    rw [heq i hi, heq j hj] at hp
    exact hlist.2 _ (hentry i hi).1 _ (hentry j hj).1 (hinj i hi j hj hne) hp
  · intro j hj
    exact ⟨(hentry j hj).1, (hentry j hj).2.1, heq j hj⟩
  · exact fun j hj hHj ↦ coded_enumeration_covers hI0 k H s hentry j hj hHj

theorem exists_filtered_companion_row (hI0 : ModelsISigma 0 M ∅)
    (K c k s n : M) :
    ∃ c' < exp2 (K * n), ∀ j < n, seqAt K c' j = seqAt K c (seqAt k s j) := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (seqAt k s (v 0))) :=
    .seq hI0 (.const K) (.const c) (.seq hI0 (.const k) (.const s) (.var 0))
  exact hf.exists_seq_code hI0 K n (fun _ _ ↦ seqAt_lt hI0 _ _ _)

end Pigeonhole_Principle.BinaryString
