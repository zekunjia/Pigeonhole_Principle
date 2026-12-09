module

public import Pigeonhole_Principle.UniversalCertificateGroupMasks

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem witnessProgram_le (hI0 : ModelsISigma 0 M ∅) (z : M) :
    witnessProgram z ≤ z := mUnpair1_le hI0 z

theorem witnessPair_le (hI0 : ModelsISigma 0 M ∅) (z : M) :
    witnessPair z ≤ z :=
  (mUnpair1_le hI0 _).trans ((mUnpair2_le hI0 _).trans (mUnpair2_le hI0 _))

theorem witnessBound_le (hI0 : ModelsISigma 0 M ∅) (z : M) :
    witnessBound z ≤ z :=
  (mUnpair2_le hI0 _).trans ((mUnpair2_le hI0 _).trans (mUnpair2_le hI0 _))

theorem witnessProgram_delta0 (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {f : (Fin r → M) → M} (hf : Delta0Function f) :
    Delta0Function (fun v ↦ witnessProgram (f v)) := .unpairLeft hI0 hf

theorem witnessPair_delta0 (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {f : (Fin r → M) → M} (hf : Delta0Function f) :
    Delta0Function (fun v ↦ witnessPair (f v)) :=
  .unpairLeft hI0 (.unpairRight hI0 (.unpairRight hI0 hf))

theorem exists_witnessGroupMask (hI0 : ModelsISigma 0 M ∅)
    (K c W z k e : M)
    (hpairs : ∀ h < k, witnessPair (seqAt W z h) =
      mPair (seqAt K c h) (witnessOriginal (seqAt W z h)))
    (hex : ∃ h < k, witnessProgram (seqAt W z h) = e) :
    ∃ hstar < k, witnessProgram (seqAt W z hstar) = e ∧
      ∃ s < exp2 (witnessPair (seqAt W z hstar) + 1),
        IsWitnessGroupMask K c W z k e s := by
  have hseq : Delta0Function (fun v : Fin 2 → M ↦ seqAt W z (v 1)) :=
    .seq hI0 (.const W) (.const z) (.var 1)
  have hpred : Delta0Definable (fun v : Fin 1 → M ↦ ∃ h < k,
      witnessProgram (seqAt W z h) = e ∧ witnessPair (seqAt W z h) = v 0) :=
    ((((witnessProgram_delta0 hI0 hseq).eq (.const e)).and
      ((witnessPair_delta0 hI0 hseq).eq (.var 0))).bounded_ex (.const k)).congr
      (fun _ ↦ Iff.rfl)
  have hnBound (h : M) : witnessPair (seqAt W z h) < exp2 W :=
    lt_of_le_of_lt (witnessPair_le hI0 _) (seqAt_lt hI0 _ _ _)
  obtain ⟨n, _hn, ⟨hstar, hhstar, he, hnstar⟩, hmax⟩ :=
    hpred.exists_greatest hI0 (exp2 W) (by
      obtain ⟨h, hh, he⟩ := hex
      exact ⟨_, hnBound h, h, hh, he, rfl⟩)
  obtain ⟨s, hs, hbits⟩ := hpred.exists_bitmask hI0 (n + 1)
  refine ⟨hstar, hhstar, he, s, by simpa only [hnstar, Matrix.cons_val_zero] using hs, ?_⟩
  intro m
  constructor
  · intro hbit
    have hm : m < n + 1 := lt_bound_of_bitM_one hs hbit
    obtain ⟨h, hh, he, hn⟩ := (hbits m hm).mp hbit
    exact ⟨h, hh, he, (hpairs h hh).symm.trans hn⟩
  · rintro ⟨h, hh, he, hm⟩
    have hn : witnessPair (seqAt W z h) = m := (hpairs h hh).trans hm
    have hm' : m ≤ n := hmax m (hn ▸ hnBound h) ⟨h, hh, he, hn⟩
    exact (hbits m ((lt_add_one_iff).mpr hm')).mpr ⟨h, hh, he, hn⟩

end Pigeonhole_Principle.Certificate
