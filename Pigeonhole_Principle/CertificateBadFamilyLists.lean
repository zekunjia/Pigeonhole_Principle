module

public import Pigeonhole_Principle.CertificateBadFamilies
public import Pigeonhole_Principle.BinaryPrefixSubcovers
public import Pigeonhole_Principle.OracleCertificateCompiler
public import Pigeonhole_Principle.CertifiedTableExactness

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

structure PairFamilyList (s : M) where
  strings : M
  witnesses : M
  count : M
  prefixFree : IsPrefixFreeList (s + 1) strings count
  witness_bound : witnesses < exp2 ((s + 1) * count)
  members : ∀ h < count,
    mPair (seqAt (s + 1) strings h) (seqAt (s + 1) witnesses h) < s + 1 ∧
      bitM s (mPair (seqAt (s + 1) strings h) (seqAt (s + 1) witnesses h)) = 1
  covers : ∀ m < s + 1, bitM s m = 1 → ∃ h < count,
    mPair (seqAt (s + 1) strings h) (seqAt (s + 1) witnesses h) = m

theorem PairFamily.exists_list (hI0 : ModelsISigma 0 M ∅) {s : M} (hs : PairFamily s) :
    Nonempty (PairFamilyList s) := by
  obtain ⟨r, _hr, hentry, hinc⟩ := exists_coded_enumeration hI0 (s + 1) s
    (cardMask (s + 1) s) le_rfl
  have hf : Delta0Function (fun v : Fin 1 → M ↦ mUnpair1 (seqAt (s + 1) r (v 0))) :=
    .unpairLeft hI0 (.seq hI0 (.const (s + 1)) (.const r) (.var 0))
  have hg : Delta0Function (fun v : Fin 1 → M ↦ mUnpair2 (seqAt (s + 1) r (v 0))) :=
    .unpairRight hI0 (.seq hI0 (.const (s + 1)) (.const r) (.var 0))
  obtain ⟨c, hc, hcs⟩ := hf.exists_seq_code hI0 (s + 1) (cardMask (s + 1) s)
    (fun h hh ↦ lt_trans (lt_of_le_of_lt (mUnpair1_le hI0 _) (hentry h hh).1) (lt_exp2 _))
  obtain ⟨w, hw, hws⟩ := hg.exists_seq_code hI0 (s + 1) (cardMask (s + 1) s)
    (fun h hh ↦ lt_trans (lt_of_le_of_lt (mUnpair2_le hI0 _) (hentry h hh).1) (lt_exp2 _))
  have heq (h : M) (hh : h < cardMask (s + 1) s) :
      mPair (seqAt (s + 1) c h) (seqAt (s + 1) w h) = seqAt (s + 1) r h := by
    rw [hcs h hh, hws h hh, mPair_mUnpair hI0]
    rfl
  refine ⟨⟨c, w, cardMask (s + 1) s, ⟨⟨hc, ?_⟩, ?_⟩, hw, ?_, ?_⟩⟩
  · intro h hh
    rw [hcs h hh]
    exact hs.1 _ (hentry h hh).1 (hentry h hh).2.1
  · intro h hh j hj hne hpre
    rw [hcs h hh, hcs j hj] at hpre
    apply hs.2 _ (hentry h hh).1 _ (hentry j hj).1
      (hentry h hh).2.1 (hentry j hj).2.1 ?_ hpre
    intro he
    rcases lt_trichotomy h j with hlt | heq | hgt
    · exact (ne_of_lt (hinc h j hlt hj)) he
    · exact hne heq
    · exact (ne_of_lt (hinc j h hgt hh)) he.symm
  · intro h hh
    rw [heq h hh]
    exact ⟨(hentry h hh).1, (hentry h hh).2.1⟩
  · intro m hm hbit
    obtain ⟨h, hh, he⟩ := coded_enumeration_covers hI0 (s + 1) s r hentry m hm hbit
    exact ⟨h, hh, (heq h hh).trans he⟩

theorem PairFamilyList.length_bound (hI0 : ModelsISigma 0 M ∅) {s : M}
    (F : PairFamilyList s) : ListLengthBound (s + 1) F.strings F.count (s + 1) := by
  intro h hh
  exact le_trans (mUnpair1_le hI0 _) (le_trans (le_mPair_left hI0 _ _) (F.members h hh).1.le)

theorem PairFamilyList.cover_iff (hI0 : ModelsISigma 0 M ∅) {s : M}
    (F : PairFamilyList s) (L A : M) :
    IsPairCoverMask s L A ↔ IsListCoverMask (s + 1) F.strings F.count L A := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨m, hm, hbit, hpre⟩
    obtain ⟨h, hh, heq⟩ := F.covers m hm hbit
    refine ⟨h, hh, ?_⟩
    rw [← heq, mUnpair1_mPair hI0] at hpre
    exact hpre
  · rintro ⟨h, hh, hpre⟩
    refine ⟨mPair (seqAt (s + 1) F.strings h) (seqAt (s + 1) F.witnesses h),
      (F.members h hh).1, (F.members h hh).2, ?_⟩
    rwa [mUnpair1_mPair hI0]

theorem Bad.exists_refuted {Z : Set M} (hI0 : ModelsISigma 0 M ∅)
    {e k s : M} (ht : Randomness.Test e Z) (hbad : Bad k s) :
    ∃ m < s + 1, bitM s m = 1 ∧ ∃ v : M,
      Refuted OracleProgram.rejectionFormula.{u} Z e k (mUnpair1 m) (mUnpair2 m) v := by
  by_contra hn
  obtain ⟨F⟩ := hbad.1.exists_list hI0
  have hcert (h : M) (hh : h < F.count) :
      Holds OracleProgram.rejectionFormula.{u} Z e k
        (seqAt (s + 1) F.strings h) (seqAt (s + 1) F.witnesses h) := by
    intro v hv
    apply hn
    refine ⟨mPair (seqAt (s + 1) F.strings h) (seqAt (s + 1) F.witnesses h),
      (F.members h hh).1, (F.members h hh).2, v, ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hv
  have hkraft := ht k (s + 1) F.strings (s + 1) F.witnesses F.count
    F.prefixFree F.witness_bound hcert
  have hbound := hkraft (s + 1) (F.length_bound hI0) _
    ((F.cover_iff hI0 _ _).mp (pairCoverFunction_spec hI0 s (s + 1)))
  exact not_lt_of_ge hbound hbad.2

end Pigeonhole_Principle.Certificate
