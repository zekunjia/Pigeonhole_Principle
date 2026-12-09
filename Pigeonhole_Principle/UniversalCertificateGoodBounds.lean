module

public import Pigeonhole_Principle.UniversalCertificateVerification
public import Pigeonhole_Principle.OracleCollection

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem Test.exists_good_bound (Z : Set M) (hI : ModelsOracleISigma 1 M Z)
    {e : M} (ht : Randomness.Test e Z) (k n : M) :
    ∃ q : M, exp2 (n + 1) ≤ q ∧ Good e Z k n q := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hr : OracleDelta0Definable Z (fun v : Fin 3 → M ↦
      Refuted OracleProgram.rejectionFormula.{u} Z e k
        (mUnpair1 (v 2)) (mUnpair2 (v 2)) (v 1)) :=
    (refuted_definable hI0 _ OracleProgram.rejectionFormula_delta0 Z).comp
      ![fun _ : Fin 3 → M ↦ e, fun _ ↦ k, fun v ↦ mUnpair1 (v 2),
        fun v ↦ mUnpair2 (v 2), fun v ↦ v 1]
      (by intro j; fin_cases j
          · exact .const e
          · exact .const k
          · exact .unpairLeft hI0 (.var 2)
          · exact .unpairRight hI0 (.var 2)
          · exact .var 1)
  have hb : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ bitM (v 0) (v 2) = 1) :=
    .of_delta0 ((Delta0Function.bit hI0 (.var 0) (.var 2)).eq (.const 1))
  have hw : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ ∃ m < n + 1,
      bitM (v 0) m = 1 ∧ Refuted OracleProgram.rejectionFormula.{u} Z e k
        (mUnpair1 m) (mUnpair2 m) (v 1)) :=
    ((hb.and hr).bounded_ex (.const (n + 1))).congr (fun _ ↦ Iff.rfl)
  have hbad : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ Bad k (v 0)) :=
    .of_delta0 ((bad_definable hI0).comp ![fun _ : Fin 2 → M ↦ k, fun v ↦ v 0]
      (by intro j; fin_cases j
          · exact .const k
          · exact .var 0))
  have hp : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ Bad k (v 0) →
      ∃ m < n + 1, bitM (v 0) m = 1 ∧
        Refuted OracleProgram.rejectionFormula.{u} Z e k (mUnpair1 m) (mUnpair2 m) (v 1)) :=
    .of_delta0 (hbad.imp hw)
  obtain ⟨b, hb⟩ := hp.uniformBound hI (exp2 (n + 1)) (by
    intro s hs
    by_cases hbad : Bad k s
    · obtain ⟨m, _hm, hbit, v, hv⟩ := hbad.exists_refuted hI0 ht
      exact ⟨v, fun _ ↦ ⟨m, lt_bound_of_bitM_one hs hbit, hbit, hv⟩⟩
    · exact ⟨0, fun h ↦ (hbad h).elim⟩)
  refine ⟨b + exp2 (n + 1), le_add_of_nonneg_left zero_le, ?_⟩
  intro s hs hbad
  obtain ⟨v, hv, hw⟩ := hb s hs
  obtain ⟨m, hm, hbit, hr⟩ := hw hbad
  exact ⟨m, hm, hbit, v, hv.trans_le (le_add_of_nonneg_right zero_le), hr⟩

@[simp] theorem witnessProgram_universalWitness (hI0 : ModelsISigma 0 M ∅) (e w n q : M) :
    witnessProgram (universalWitness e w n q) = e := by
  simp only [witnessProgram, universalWitness, mUnpair1_mPair hI0]

@[simp] theorem witnessOriginal_universalWitness (hI0 : ModelsISigma 0 M ∅) (e w n q : M) :
    witnessOriginal (universalWitness e w n q) = w := by
  simp only [witnessOriginal, universalWitness, mUnpair2_mPair hI0, mUnpair1_mPair hI0]

@[simp] theorem witnessPair_universalWitness (hI0 : ModelsISigma 0 M ∅) (e w n q : M) :
    witnessPair (universalWitness e w n q) = n := by
  simp only [witnessPair, universalWitness, mUnpair2_mPair hI0, mUnpair1_mPair hI0]

@[simp] theorem witnessBound_universalWitness (hI0 : ModelsISigma 0 M ∅) (e w n q : M) :
    witnessBound (universalWitness e w n q) = q := by
  simp only [witnessBound, universalWitness, mUnpair2_mPair hI0]

end Pigeonhole_Principle.Certificate
