module

public import Pigeonhole_Principle.OracleTreeThresholds

@[expose] public section

namespace Pigeonhole_Principle.BinaryTree

open ExpArith BinaryString

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem exists_common_threshold_stage (hI : ModelsOracleISigma 1 M Z)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1)))
    (htree : ∀ e : M, IsTree (T e)) (i a : M) :
    ∃ s : M, ∀ e < a, ∀ b < exp2 (i + a + 2) + 1, ∀ L : M,
      BelowThreshold T e (i + e + 2) b L → BelowThreshold T e (i + e + 2) b s := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hlevels := exists_levelMask_of_delta0 hI.zero hT
  let D := a + (exp2 (i + a + 2) + 1)
  let B := pairIndexBound D
  have hc : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      BelowThreshold T (mUnpair1 (v 0)) (i + mUnpair1 (v 0) + 2) (mUnpair2 (v 0)) (v 1)) :=
    (belowThreshold_definable hI0 hT).comp
      ![fun v : Fin 2 → M ↦ mUnpair1 (v 0),
        fun v ↦ i + mUnpair1 (v 0) + 2,
        fun v ↦ mUnpair2 (v 0), fun v ↦ v 1]
      (by intro j; fin_cases j
          · exact .unpairLeft hI0 (.var 0)
          · exact ((Delta0Function.const i).add (.unpairLeft hI0 (.var 0))).add (.const 2)
          · exact .unpairRight hI0 (.var 0)
          · exact .var 1)
  have hevent : OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ ∃ L : M,
      BelowThreshold T (mUnpair1 (v 0)) (i + mUnpair1 (v 0) + 2) (mUnpair2 (v 0)) L) :=
    (OracleSigmaDefinable.ex (OracleArithDefinable.of_delta0 hc)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨A, _hA, hbits⟩ := hevent.exists_bitmask hI B
  have hbit : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ bitM A (v 0) = 1) :=
    .of_delta0 ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1))
  have hp : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ bitM A (v 0) = 1 →
      BelowThreshold T (mUnpair1 (v 0)) (i + mUnpair1 (v 0) + 2) (mUnpair2 (v 0)) (v 1)) :=
    OracleArithDefinable.of_delta0 (hbit.imp hc)
  obtain ⟨s, hs⟩ := hp.uniformBound hI B (by
    intro q hq
    by_cases hqA : bitM A q = 1
    · obtain ⟨L, hL⟩ := (hbits q hq).mp hqA
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨0, fun h ↦ (hqA h).elim⟩)
  refine ⟨s, fun e he b hb L hL ↦ ?_⟩
  have hpair : mPair e b < B :=
    mPair_lt_pairIndexBound hI0 (he.le.trans le_self_add) (hb.le.trans le_add_self)
  have hqA : bitM A (mPair e b) = 1 := (hbits _ hpair).mpr
    ⟨L, by simpa only [Matrix.cons_val_zero, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hL⟩
  obtain ⟨t, ht, hstage⟩ := hs (mPair e b) hpair
  have hcross : BelowThreshold T e (i + e + 2) b t := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hstage hqA
  exact hcross.mono hI0 htree hlevels ht.le

theorem exists_common_good_levels (hI : ModelsOracleISigma 1 M Z)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1)))
    (htree : ∀ e : M, IsTree (T e)) (i a : M) :
    ∃ s : M, ∀ e < a, GoodLevel (T e) (i + e + 2) s := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨s, hs⟩ := exists_common_threshold_stage hI hT htree i a
  refine ⟨s, fun e he A hA L _hsL B hB ↦ ?_⟩
  let m := i + e + 2
  let r := divM (exp2 m * cardMask (exp2 s) A) (exp2 s)
  have hfloor : exp2 s * r + modM (exp2 m * cardMask (exp2 s) A) (exp2 s) =
      exp2 m * cardMask (exp2 s) A := mul_divM_add_modM hI0 (exp2_pos s)
  have hlower : exp2 s * r ≤ exp2 m * cardMask (exp2 s) A := le_self_add.trans hfloor.le
  have hr : r ≤ exp2 m := by
    apply (mul_le_mul_iff_right₀ (exp2_pos s)).mp
    calc
      exp2 s * r ≤ exp2 m * cardMask (exp2 s) A := hlower
      _ ≤ exp2 m * exp2 s := mul_le_mul_of_nonneg_left (cardMask_le hI0 _ _) zero_le
      _ = exp2 s * exp2 m := mul_comm _ _
  have hrb : r < exp2 (i + a + 2) + 1 := by
    apply lt_add_one_iff.mpr
    exact hr.trans (exp2_mono (add_le_add (add_le_add le_rfl he.le) le_rfl))
  have hkeep : exp2 L * r ≤ exp2 m * cardMask (exp2 L) B := by
    apply le_of_not_gt
    intro hlt
    have hcross : BelowThreshold T e (i + e + 2) r L :=
      (belowThreshold_iff_mask hI0 hB).mpr (by simpa only [mul_comm] using hlt)
    have hbad := (belowThreshold_iff_mask hI0 hA).mp (hs e he r hrb L hcross)
    exact not_lt_of_ge hlower (by simpa only [mul_comm] using hbad)
  have hupper : exp2 m * cardMask (exp2 s) A < exp2 s * (r + 1) := by
    calc
      exp2 m * cardMask (exp2 s) A = exp2 s * r +
          modM (exp2 m * cardMask (exp2 s) A) (exp2 s) := hfloor.symm
      _ < exp2 s * r + exp2 s := add_lt_add_right (modM_lt hI0 (exp2_pos s)) _
      _ = exp2 s * (r + 1) := by ring
  apply le_of_lt
  calc
    exp2 (i + e + 2) * cardMask (exp2 s) A * exp2 L < exp2 s * (r + 1) * exp2 L :=
      mul_lt_mul_of_pos_right hupper (exp2_pos L)
    _ = exp2 s * (exp2 L * r) + exp2 s * exp2 L := by ring
    _ ≤ exp2 s * (exp2 m * cardMask (exp2 L) B) + exp2 s * exp2 L :=
      add_le_add_left (mul_le_mul_of_nonneg_left hkeep zero_le) _
    _ = exp2 (i + e + 2) * cardMask (exp2 L) B * exp2 s + exp2 s * exp2 L := by
      dsimp only [m]
      ring

end Pigeonhole_Principle.BinaryTree
