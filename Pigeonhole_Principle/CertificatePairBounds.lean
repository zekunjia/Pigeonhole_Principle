module

public import Pigeonhole_Principle.CertificateTreeDefinability
public import Pigeonhole_Principle.OracleCollection

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

theorem refutedPair_definable (hI0 : ModelsISigma 0 M ∅) (R : OracleFormula 3)
    (hR : R.IsSigma0) (Z : Set M) (e i : M) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      Refuted R Z e i (mUnpair1 (v 0)) (mUnpair2 (v 0)) (v 1)) := by
  exact ((refuted_definable hI0 R hR Z).comp
    ![fun _ : Fin 2 → M ↦ e, fun _ ↦ i, fun v ↦ mUnpair1 (v 0),
      fun v ↦ mUnpair2 (v 0), fun v ↦ v 1]
    (by intro j; fin_cases j
        · exact .const e
        · exact .const i
        · exact .unpairLeft hI0 (.var 0)
        · exact .unpairRight hI0 (.var 0)
        · exact .var 1)).congr (fun _ ↦ Iff.rfl)

theorem certifiedPair_pi1 (hI0 : ModelsISigma 0 M ∅) (R : OracleFormula 3)
    (hR : R.IsSigma0) (Z : Set M) (e i : M) :
    OraclePiDefinable 1 Z (fun v : Fin 1 → M ↦
      Valid (mUnpair1 (v 0)) ∧ Holds R Z e i (mUnpair1 (v 0)) (mUnpair2 (v 0))) := by
  have hc : OraclePiDefinable 1 Z (fun v : Fin 1 → M ↦
      Holds R Z e i (mUnpair1 (v 0)) (mUnpair2 (v 0))) :=
    (OraclePiDefinable.all (n := 0)
      (OracleArithDefinable.of_delta0 (refutedPair_definable hI0 R hR Z e i).not)).congr
        (fun _ ↦ Iff.rfl)
  have hv : OracleDelta0Definable Z (fun v : Fin 1 → M ↦ Valid (mUnpair1 (v 0))) :=
    .of_delta0 ((valid_definable hI0).comp ![fun v : Fin 1 → M ↦ mUnpair1 (v 0)]
      (by intro j; fin_cases j; exact .unpairLeft hI0 (.var 0)))
  exact (hc.and_delta0 hv).congr (fun _ ↦ and_comm)

theorem exists_certifiedPair_mask_and_refutation_bound
    {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (R : OracleFormula 3) (hR : R.IsSigma0) (e i B : M) :
    ∃ C < exp2 B,
      (∀ j < B, bitM C j = 1 ↔
        Valid (mUnpair1 j) ∧ Holds R Z e i (mUnpair1 j) (mUnpair2 j)) ∧
      ∃ Q : M, ∀ j < B, Valid (mUnpair1 j) → bitM C j ≠ 1 →
        ∃ v < Q, Refuted R Z e i (mUnpair1 j) (mUnpair2 j) v := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨C, hC, hbits⟩ := (certifiedPair_pi1 hI0 R hR Z e i).exists_bitmask hI B
  have hvalid : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ Valid (mUnpair1 (v 0))) :=
    .of_delta0 ((valid_definable hI0).comp ![fun v : Fin 2 → M ↦ mUnpair1 (v 0)]
      (by intro j; fin_cases j; exact .unpairLeft hI0 (.var 0)))
  have hbit : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ bitM C (v 0) ≠ 1) :=
    .of_delta0 ((Delta0Function.bit hI0 (.const C) (.var 0)).eq (.const 1)).not
  have hp : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      (Valid (mUnpair1 (v 0)) ∧ bitM C (v 0) ≠ 1) →
        Refuted R Z e i (mUnpair1 (v 0)) (mUnpair2 (v 0)) (v 1)) :=
    (hvalid.and hbit).imp (refutedPair_definable hI0 R hR Z e i)
  obtain ⟨Q, hQ⟩ := OracleSigmaDefinable.uniformBound
    (OracleArithDefinable.of_delta0 hp : OracleSigmaDefinable 1 Z _) hI B (by
      intro j hj
      by_cases h : Valid (mUnpair1 j) ∧ bitM C j ≠ 1
      · have hn : ¬ Holds R Z e i (mUnpair1 j) (mUnpair2 j) :=
          fun hc ↦ h.2 ((hbits j hj).mpr ⟨h.1, hc⟩)
        obtain ⟨v, hv⟩ := not_holds_iff.mp hn
        exact ⟨v, fun _ ↦ hv⟩
      · exact ⟨0, fun hh ↦ (h hh).elim⟩)
  refine ⟨C, hC, hbits, Q, ?_⟩
  intro j hj hv hn
  obtain ⟨v, hvQ, hr⟩ := hQ j hj
  exact ⟨v, hvQ, hr ⟨hv, hn⟩⟩

end Pigeonhole_Principle.Certificate
