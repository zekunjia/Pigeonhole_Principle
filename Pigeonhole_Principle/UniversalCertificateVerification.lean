module

public import Pigeonhole_Principle.UniversalCertificateGroupConstruction

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem universal_finite_verification (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) (i K c W z k Q : M)
    (hlist : IsPrefixFreeList K c k) (hQ : 0 < Q)
    (hbound : ∀ h < k, witnessBound (seqAt W z h) < Q)
    (hpass : ∀ h < k, ∀ v < Q, UniversalMatrix Z i (seqAt K c h) (seqAt W z h) v) :
    KraftBound (i + 1) K c k := by
  have hpairs (h : M) (hh : h < k) := (hpass h hh 0 hQ).1
  have howner : Delta0Function
      (fun v : Fin 1 → M ↦ witnessProgram (seqAt W z (v 0))) :=
    witnessProgram_delta0 hI0 (.seq hI0 (.const W) (.const z) (.var 0))
  apply grouped_kraft_bound hI0 (i + 1) K c k (exp2 W)
    (fun h ↦ witnessProgram (seqAt W z h)) howner hlist
    (fun h _hh ↦ lt_of_le_of_lt (witnessProgram_le hI0 _) (seqAt_lt hI0 _ _ _))
  intro e _he L hL A hA
  by_cases hex : ∃ h < k, witnessProgram (seqAt W z h) = e
  · obtain ⟨hstar, hhstar, he, s, hs, hmask⟩ :=
      exists_witnessGroupMask hI0 K c W z k e hpairs hex
    have hnotbad : ¬ Bad (i + e + 2) s := by
      intro hbad
      have hgood := (hpass hstar hhstar 0 hQ).2.2.1
      rw [he] at hgood
      obtain ⟨m, _hm, hbit, v, hv, hrej⟩ := hgood s hs hbad
      obtain ⟨h, hh, heh, hpair⟩ := (hmask m).mp hbit
      have hno := (hpass h hh v (hv.trans (hbound hstar hhstar))).2.2.2
      rw [heh] at hno
      apply hno
      simpa only [← hpair, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hrej
    have hbudget := hmask.kraft_bound hI0 hlist hnotbad hL hA
    have hexp : i + 1 + e + 1 = i + e + 2 := by ring
    rw [hexp]
    exact hbudget
  · have hz : cardMask (exp2 L) A = 0 :=
      cardMask_eq_zero_of_no_bits hI0 (by
        intro x hx hbit
        obtain ⟨h, hh, heh, _hp⟩ := (hA.2 x hx).mp hbit
        exact hex ⟨h, hh, heh⟩)
    simp only [hz, mul_zero]
    exact zero_le

theorem kraftBound_mono {a b K c k : M} (hab : a ≤ b)
    (hb : KraftBound b K c k) : KraftBound a K c k := by
  intro L hL A hA
  exact (mul_le_mul_of_nonneg_right (exp2_strictMono.monotone hab) zero_le).trans
    (hb L hL A hA)

theorem universalIndex_isTest (Z : Set M) (hI : ModelsOracleISigma 1 M Z) :
    Randomness.Test (universalIndex.eval Fin.elim0) Z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  intro i K c W z k hlist _hz hcert
  apply kraftBound_mono (show i ≤ i + 1 from le_add_of_nonneg_right zero_le)
  apply universal_finite_verification hI0 Z i K c W z k (exp2 W) hlist (exp2_pos W)
  · intro h _hh
    exact lt_of_le_of_lt (witnessBound_le hI0 _) (seqAt_lt hI0 _ _ _)
  · intro h hh v _hv
    exact (universalIndex_spec Z hI i _ _).mp (hcert h hh) v

end Pigeonhole_Principle.Certificate
