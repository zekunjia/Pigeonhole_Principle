module

public import Pigeonhole_Principle.CertificatePairBounds
public import Pigeonhole_Principle.CodedPrefixSubcoverLabels
public import Pigeonhole_Principle.UniversalCertificateVerification
public import Pigeonhole_Principle.DefinablePairColoring

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

def Captured (e : M) (Z : Set M) (i Q L u : M) : Prop :=
  ∃ σ w : M, Prefix σ (mk L u) ∧ w < Q ∧ Randomness.Cert e Z i σ w

theorem captured_iff_restrict (hI0 : ModelsISigma 0 M ∅)
    (e : M) (Z : Set M) (i Q L u : M) (hu : u < exp2 L) :
    Captured e Z i Q L u ↔
      ∃ l ≤ L, ∃ w < Q, Randomness.Cert e Z i (restrict (mk L u) l) w := by
  constructor
  · rintro ⟨σ, w, hp, hw, hc⟩
    refine ⟨length σ, ?_, w, hw, ?_⟩
    · simpa only [length_mk hI0] using hp.2.2.1
    · rw [(prefix_iff_restrict hI0).mp hp |>.2.2]
      exact hc
  · rintro ⟨l, hl, w, hw, hc⟩
    refine ⟨restrict (mk L u) l, w, ?_, hw, hc⟩
    exact restrict_prefix hI0 (valid_mk hI0 hu) (by simpa only [length_mk hI0] using hl)

theorem exists_captureMask_and_bound {Z : Set M} {e : M}
    (hI : ModelsOracleISigma 1 M Z) (ht : Randomness.Test e Z) (i Q L : M) :
    ∃ U < exp2 (exp2 L),
      (∀ u < exp2 L, bitM U u = 1 ↔ Captured e Z i Q L u) ∧
      exp2 i * cardMask (exp2 L) U ≤ exp2 L := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  let B := pairIndexBound (mk L (exp2 L) + Q)
  obtain ⟨C₀, _hC₀, hC₀bits⟩ := (certifiedPair_pi1 hI0
    OracleProgram.rejectionFormula OracleProgram.rejectionFormula_delta0 Z e i).exists_bitmask hI B
  have hp : Delta0Definable (fun v : Fin 1 → M ↦ bitM C₀ (v 0) = 1 ∧
      length (mUnpair1 (v 0)) ≤ L ∧ mUnpair2 (v 0) < Q) :=
    ((Delta0Function.bit hI0 (.const C₀) (.var 0)).eq (.const 1)).and
      (((Delta0Function.unpairLeft hI0 (.unpairLeft hI0 (.var 0))).le (.const L)).and
        ((Delta0Function.unpairRight hI0 (.var 0)).lt (.const Q)))
  obtain ⟨C, _hC, hCbits⟩ := hp.exists_bitmask hI0 B
  simp only [Matrix.cons_val_zero] at hC₀bits hCbits
  have hCs (j : M) (hj : j < B) : bitM C j = 1 ↔
      Valid (mUnpair1 j) ∧ length (mUnpair1 j) ≤ L ∧
        mUnpair2 j < Q ∧ Randomness.Cert e Z i (mUnpair1 j) (mUnpair2 j) := by
    rw [hCbits j hj, hC₀bits j hj]
    change ((Valid (mUnpair1 j) ∧ Randomness.Cert e Z i (mUnpair1 j) (mUnpair2 j)) ∧
      length (mUnpair1 j) ≤ L ∧ mUnpair2 j < Q) ↔ _
    tauto
  have hbody : Delta0Definable (fun v : Fin 2 → M ↦
      bitM C (v 1) = 1 ∧ Prefix (mUnpair1 (v 1)) (mk L (v 0))) :=
    ((Delta0Function.bit hI0 (.const C) (.var 1)).eq (.const 1)).and
      ((prefix_definable hI0).comp
        ![fun v : Fin 2 → M ↦ mUnpair1 (v 1), fun v ↦ mk L (v 0)]
        (by intro j; fin_cases j
            · exact .unpairLeft hI0 (.var 1)
            · exact .pair hI0 (.const L) (.var 0)))
  have hUdef : Delta0Definable (fun v : Fin 1 → M ↦
      ∃ j < B, bitM C j = 1 ∧ Prefix (mUnpair1 j) (mk L (v 0))) :=
    (hbody.bounded_ex (.const B)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨U, hU, hUbits⟩ := hUdef.exists_bitmask hI0 (exp2 L)
  simp only [Matrix.cons_val_zero] at hUbits
  have hUs (u : M) (hu : u < exp2 L) : bitM U u = 1 ↔ Captured e Z i Q L u := by
    rw [hUbits u hu]
    constructor
    · rintro ⟨j, hj, hCj, hpj⟩
      obtain ⟨_, _, hw, hc⟩ := (hCs j hj).mp hCj
      exact ⟨mUnpair1 j, mUnpair2 j, hpj, hw, hc⟩
    · rintro ⟨σ, w, hpre, hw, hc⟩
      have hσ : σ ≤ mk L (exp2 L) :=
        (hpre.code_le hI0).trans (mPair_mono_right hI0 hu.le)
      have hj : mPair σ w < B := mPair_lt_pairIndexBound hI0
        (hσ.trans le_self_add) (hw.le.trans le_add_self)
      have hlen : length σ ≤ L := by simpa only [length_mk hI0] using hpre.2.2.1
      refine ⟨mPair σ w, hj, ?_, ?_⟩
      · apply (hCs _ hj).mpr
        simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using ⟨hpre.1, hlen, hw, hc⟩
      · simpa only [mUnpair1_mPair hI0] using hpre
  obtain ⟨c, w, k, hfree, hw, hpass, _hentries, hcover⟩ :=
    exists_labeled_prefixFree_subcover hI0 (B := B) (C := C)
      (P := fun σ z ↦ length σ ≤ L ∧ z < Q ∧ Randomness.Cert e Z i σ z)
      (fun j hj hCj ↦ (hCs j hj).mp hCj)
  have hK : KraftBound i B c k := ht i B c B w k hfree hw
    (fun h hh ↦ (hpass h hh).2.2)
  have hL : ListLengthBound B c k L := fun h hh ↦ (hpass h hh).1
  obtain ⟨A, hA⟩ := exists_listCoverMask hI0 B c k L
  have hsub : ∀ u < exp2 L, bitM U u = 1 → bitM A u = 1 := by
    intro u hu hUu
    obtain ⟨j, hj, hCj, hpre⟩ := (hUbits u hu).mp hUu
    obtain ⟨h, hh, hpj⟩ := hcover j hj hCj
    exact (hA.2 u hu).mpr ⟨h, hh, hpj.trans hpre⟩
  have hcard : cardMask (exp2 L) U ≤ cardMask (exp2 L) A := by
    apply cardMask_le_of_bits_le hI0
    intro u hu
    rcases bitM_eq_zero_or_one hI0 U u with h0 | h1
    · rw [h0]
      exact zero_le
    · rw [h1, hsub u hu h1]
  exact ⟨U, hU, hUs, le_trans (mul_le_mul_of_nonneg_left hcard zero_le) (hK L hL A hA)⟩

theorem captureMask_bound {Z : Set M} {e : M}
    (hI : ModelsOracleISigma 1 M Z) (ht : Randomness.Test e Z) (i Q L U : M)
    (hU : ∀ u < exp2 L, bitM U u = 1 ↔ Captured e Z i Q L u) :
    exp2 i * cardMask (exp2 L) U ≤ exp2 L := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨V, _hV, hVs, hbound⟩ := exists_captureMask_and_bound hI ht i Q L
  have hcard : cardMask (exp2 L) U = cardMask (exp2 L) V := by
    apply cardMask_congr hI0
    intro u hu
    exact bitM_eq_of_one_iff hI0 U V u ((hU u hu).trans (hVs u hu).symm)
  rwa [hcard]

theorem exists_universalCaptureMask_and_bound {Z : Set M}
    (hI : ModelsOracleISigma 1 M Z) (i Q L : M) :
    ∃ U < exp2 (exp2 L),
      (∀ u < exp2 L, bitM U u = 1 ↔
        Captured (universalIndex.eval Fin.elim0) Z i Q L u) ∧
      exp2 i * cardMask (exp2 L) U ≤ exp2 L :=
  exists_captureMask_and_bound hI (universalIndex_isTest Z hI) i Q L

end Pigeonhole_Principle.Certificate
