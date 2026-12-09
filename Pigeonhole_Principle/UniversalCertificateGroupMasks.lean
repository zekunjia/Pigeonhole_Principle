module

public import Pigeonhole_Principle.UniversalCertificateDefinition
public import Pigeonhole_Principle.CertificateBadFamilyLists
public import Pigeonhole_Principle.GroupedCylinderBounds

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

def IsWitnessGroupMask (K c W z k e s : M) : Prop :=
  ∀ m : M, bitM s m = 1 ↔ ∃ h < k,
    witnessProgram (seqAt W z h) = e ∧
    mPair (seqAt K c h) (witnessOriginal (seqAt W z h)) = m

theorem IsWitnessGroupMask.pairFamily (hI0 : ModelsISigma 0 M ∅)
    {K c W z k e s : M} (hs : IsWitnessGroupMask K c W z k e s)
    (hlist : IsPrefixFreeList K c k) : PairFamily s := by
  constructor
  · intro m _hm hbit
    obtain ⟨h, hh, _he, rfl⟩ := (hs m).mp hbit
    rw [mUnpair1_mPair hI0]
    exact hlist.1.2 h hh
  · intro m _hm m' _hm' hbit hbit' hne hpre
    obtain ⟨h, hh, _he, hm⟩ := (hs m).mp hbit
    obtain ⟨j, hj, _he', hjm⟩ := (hs m').mp hbit'
    have hne' : h ≠ j := by
      intro heq
      apply hne
      rw [← hm, ← hjm, heq]
    apply hlist.2 h hh j hj hne'
    simpa only [← hm, ← hjm, mUnpair1_mPair hI0] using hpre

theorem IsWitnessGroupMask.cover_iff (hI0 : ModelsISigma 0 M ∅)
    {K c W z k e s : M} (hs : IsWitnessGroupMask K c W z k e s) (L A : M) :
    IsPairCoverMask s L A ↔
      IsGroupCoverMask K c k L (fun h ↦ witnessProgram (seqAt W z h)) e A := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨m, _hm, hbit, hp⟩
    obtain ⟨h, hh, he, rfl⟩ := (hs m).mp hbit
    exact ⟨h, hh, he, by simpa only [mUnpair1_mPair hI0] using hp⟩
  · rintro ⟨h, hh, he, hp⟩
    have hbit := (hs (mPair (seqAt K c h) (witnessOriginal (seqAt W z h)))).mpr
      ⟨h, hh, he, rfl⟩
    refine ⟨_, lt_bound_of_bitM_one (lt_of_le_of_lt (le_add_of_nonneg_right (show (0 : M) ≤ 1 from zero_le)) (lt_exp2 _)) hbit,
      hbit, ?_⟩
    simpa only [mUnpair1_mPair hI0] using hp

theorem IsWitnessGroupMask.list_length_bound (hI0 : ModelsISigma 0 M ∅)
    {K c W z k e s L : M} (hs : IsWitnessGroupMask K c W z k e s)
    (F : PairFamilyList s) (hL : ListLengthBound K c k L) :
    ListLengthBound (s + 1) F.strings F.count L := by
  intro j hj
  obtain ⟨h, hh, _he, heq⟩ := (hs _).mp (F.members j hj).2
  have hstr := (mPair_injective hI0 heq).1
  rw [← hstr]
  exact hL h hh

theorem IsWitnessGroupMask.kraft_bound (hI0 : ModelsISigma 0 M ∅)
    {K c W z k e s b L A : M} (hs : IsWitnessGroupMask K c W z k e s)
    (hlist : IsPrefixFreeList K c k) (hbad : ¬ Bad b s)
    (hL : ListLengthBound K c k L)
    (hA : IsGroupCoverMask K c k L (fun h ↦ witnessProgram (seqAt W z h)) e A) :
    exp2 b * cardMask (exp2 L) A ≤ exp2 L := by
  have hfamily := hs.pairFamily hI0 hlist
  obtain ⟨F⟩ := hfamily.exists_list hI0
  have hb : exp2 b * cardMask (exp2 (s + 1))
      (pairCoverFunction.eval ![s, s + 1]) ≤ exp2 (s + 1) := by
    by_contra hn
    exact hbad ⟨hfamily, lt_of_not_ge hn⟩
  have hk : KraftBound b (s + 1) F.strings F.count :=
    (kraftBound_iff_at_level hI0 F.prefixFree (F.length_bound hI0)
      ((F.cover_iff hI0 _ _).mp (pairCoverFunction_spec hI0 s (s + 1)))).mpr hb
  exact hk L (hs.list_length_bound hI0 F hL) A
    ((F.cover_iff hI0 _ _).mp ((hs.cover_iff hI0 L A).mpr hA))

end Pigeonhole_Principle.Certificate
