module

public import Pigeonhole_Principle.WitnessRanks
public import Pigeonhole_Principle.OracleCollection
public import Pigeonhole_Principle.OracleEmptyInterpretation
public import Pigeonhole_Principle.UnpairDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_coded_least_pi1_witnesses
    (hI : ModelsFirstOrderISigma 1 M)
    {D : M → M → M → Prop}
    (hD : Delta0Definable (fun v : Fin 3 → M ↦ D (v 0) (v 1) (v 2)))
    (I W B : M)
    (htotal : ∀ x < I, bitM W x = 1 → ∃ q < B, ∀ v, D x q v) :
    ∃ T Q : M, T < exp2 (B * I) ∧
      ∀ x < I, bitM W x = 1 →
        seqAt B T x < B ∧ (∀ v, D x (seqAt B T x) v) ∧
          ∀ q < seqAt B T x, ∃ v < Q, ¬ D x q v := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let R : M := mPair I B + 1
  have hpair (x q : M) (hx : x < I) (hq : q < B) : mPair x q < R := by
    apply lt_of_le_of_lt _ (ExpArith.lt_add_one _)
    exact (mPair_mono_left hI0 hx.le).trans (mPair_mono_right hI0 hq.le)
  have hPi : PiDefinable 1 (fun v : Fin 2 → M ↦ ∀ z, D (v 0) (v 1) z) :=
    (hD.pi 1).all
  have hdecode : PiDefinable 1 (fun v : Fin 1 → M ↦
      ∀ z, D (mUnpair1 (v 0)) (mUnpair2 (v 0)) z) :=
    hPi.comp ![fun v : Fin 1 → M ↦ mUnpair1 (v 0), fun v ↦ mUnpair2 (v 0)]
      (by intro j; fin_cases j
          · exact .unpairLeft hI0 (.var 0)
          · exact .unpairRight hI0 (.var 0))
  obtain ⟨C, _hC, hCbits⟩ := hdecode.exists_bitmask hI R
  have hbits (x q : M) (hx : x < I) (hq : q < B) :
      bitM C (mPair x q) = 1 ↔ ∀ z, D x q z := by
    simpa only [Matrix.cons_val_zero, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0] using hCbits (mPair x q) (hpair x q hx hq)
  have hRef : Delta0Definable (fun v : Fin 2 → M ↦
      bitM C (v 0) ≠ 1 → ¬ D (mUnpair1 (v 0)) (mUnpair2 (v 0)) (v 1)) :=
    ((Delta0Function.bit hI0 (.const C) (.var 0)).eq (.const 1)).not.imp
      ((hD.comp ![fun v : Fin 2 → M ↦ mUnpair1 (v 0),
          fun v ↦ mUnpair2 (v 0), fun v ↦ v 1]
        (by intro j; fin_cases j
            · exact .unpairLeft hI0 (.var 0)
            · exact .unpairRight hI0 (.var 0)
            · exact .var 1)).not)
  obtain ⟨Q, hQ⟩ := OracleSigmaDefinable.uniformBound
    (OracleArithDefinable.of_delta0 (OracleDelta0Definable.of_delta0 hRef) :
      OracleSigmaDefinable 1 (∅ : Set M) _)
    (oracleISigma_empty_of_firstOrder hI) R (by
      intro j hj
      by_cases hb : bitM C j = 1
      · exact ⟨0, fun hn ↦ (hn hb).elim⟩
      · have hn : ¬ ∀ z, D (mUnpair1 j) (mUnpair2 j) z := by
          intro hh
          exact hb ((hCbits j hj).mpr hh)
        obtain ⟨z, hz⟩ := not_forall.mp hn
        exact ⟨z, fun _ ↦ hz⟩)
  let L : M → M → Prop := fun x q ↦
    q < B ∧ bitM C (mPair x q) = 1 ∧ ∀ r < q, bitM C (mPair x r) ≠ 1
  have hL : Delta0Definable (fun v : Fin 2 → M ↦ L (v 0) (v 1)) := by
    have hp : Delta0Definable (fun v : Fin 3 → M ↦
        bitM C (mPair (v 0) (v 2)) ≠ 1) :=
      ((Delta0Function.bit hI0 (.const C)
        (.pair hI0 (.var 0) (.var 2))).eq (.const 1)).not
    exact ((Delta0Function.var 1).lt (.const B)).and
      (((Delta0Function.bit hI0 (.const C)
        (.pair hI0 (.var 0) (.var 1))).eq (.const 1)).and
          (hp.bounded_all (.var 1)))
  have hrow : Delta0Definable (fun v : Fin 2 → M ↦
      bitM W (v 0) = 1 → L (v 0) (v 1)) :=
    ((Delta0Function.bit hI0 (.const W) (.var 0)).eq (.const 1)).imp hL
  obtain ⟨T, hT, hTrow⟩ := hrow.exists_seq_code hI0 B I (by
    intro x hx
    by_cases hw : bitM W x = 1
    · obtain ⟨q, hq, htrue⟩ := htotal x hx hw
      have hPred : Delta0Definable (fun v : Fin 1 → M ↦
          v 0 < B ∧ bitM C (mPair x (v 0)) = 1) :=
        ((Delta0Function.var 0).lt (.const B)).and
          ((Delta0Function.bit hI0 (.const C)
            (.pair hI0 (.const x) (.var 0))).eq (.const 1))
      obtain ⟨q', ⟨hq', hb'⟩, hmin⟩ := hPred.exists_least hI0
        ⟨q, hq, (hbits x q hx hq).mpr htrue⟩
      refine ⟨q', lt_trans hq' (lt_exp2 B), fun _ ↦ ⟨hq', hb', ?_⟩⟩
      intro r hr hb
      exact hmin r hr ⟨lt_trans hr hq', hb⟩
    · exact ⟨0, exp2_pos B, fun hh ↦ (hw hh).elim⟩)
  refine ⟨T, Q, hT, fun x hx hw ↦ ?_⟩
  obtain ⟨hq, hb, hmin⟩ := hTrow x hx hw
  refine ⟨hq, (hbits x _ hx hq).mp hb, fun q hqq ↦ ?_⟩
  obtain ⟨v, hv, href⟩ := hQ (mPair x q) (hpair x q hx (lt_trans hqq hq))
  refine ⟨v, hv, ?_⟩
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
    mUnpair1_mPair hI0, mUnpair2_mPair hI0] using href (hmin q hqq)

end Pigeonhole_Principle
