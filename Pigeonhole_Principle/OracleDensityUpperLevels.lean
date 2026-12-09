module

public import Pigeonhole_Principle.OracleDensityGoodLevels

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem OracleSigmaDefinable.exists_greatest {P : (Fin 1 → M) → Prop}
    (hP : OracleSigmaDefinable 1 Z P) (hI : ModelsOracleISigma 1 M Z)
    (a : M) (hex : ∃ x < a, P ![x]) :
    ∃ x < a, P ![x] ∧ ∀ y < a, P ![y] → y ≤ x := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨A, _hA, hbits⟩ := hP.exists_bitmask hI a
  have hb : Delta0Definable (fun v : Fin 1 → M ↦ bitM A (v 0) = 1) :=
    (Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1)
  obtain ⟨x, hx, hAx, hmax⟩ := hb.exists_greatest hI0 a (by
    obtain ⟨x, hx, hp⟩ := hex
    exact ⟨x, hx, (hbits x hx).mpr hp⟩)
  exact ⟨x, hx, (hbits x hx).mp hAx,
    fun y hy hp ↦ hmax y hy ((hbits y hy).mpr hp)⟩

def DyadicUpperGoodLevel (R : M → M → Prop) (m L c : M) : Prop :=
  R L c ∧ ∀ L' c' : M, R L' c' →
    exp2 m * c' * exp2 L < exp2 m * c * exp2 L' + exp2 L * exp2 L'

theorem exists_upper_good_level_of_sigma1
    (hI : ModelsOracleISigma 1 M Z) {R : M → M → Prop}
    (hR : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (htotal : ∀ L : M, ∃ c : M, R L c)
    (a : M) (hbound : ∀ L c : M, R L c → c ≤ a * exp2 L) (m : M) :
    ∃ L c : M, DyadicUpperGoodLevel R m L c := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hbucket : Delta0Definable (fun v : Fin 3 → M ↦
      divM (exp2 m * v 2) (exp2 (v 1)) = v 0) :=
    (Delta0Function.quotient hI0 ((Delta0Function.const (exp2 m)).mul (.var 2))
      (Delta0Function.var 1).exp2).eq (.var 0)
  have hb : OracleSigmaDefinable 1 Z (fun v : Fin 3 → M ↦
      R (v 1) (v 2) ∧ divM (exp2 m * v 2) (exp2 (v 1)) = v 0) :=
    (hR.reindex ![1, 2]).and_delta0 (OracleDelta0Definable.of_delta0 hbucket)
  have hp : OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦
      ∃ L c : M, R L c ∧ divM (exp2 m * c) (exp2 L) = v 0) :=
    (OracleSigmaDefinable.ex (OracleSigmaDefinable.ex hb)).congr (fun _ ↦ Iff.rfl)
  have hquot (L c : M) (hc : R L c) :
      divM (exp2 m * c) (exp2 L) < a * exp2 m + 1 := by
    apply lt_add_one_iff.mpr
    apply (mul_le_mul_iff_right₀ (exp2_pos L)).mp
    calc
      exp2 L * divM (exp2 m * c) (exp2 L) ≤ exp2 m * c :=
        le_self_add.trans (mul_divM_add_modM hI0 (exp2_pos L)).le
      _ ≤ exp2 m * (a * exp2 L) :=
        mul_le_mul_of_nonneg_left (hbound L c hc) zero_le
      _ = exp2 L * (a * exp2 m) := by ring
  obtain ⟨c₀, hc₀⟩ := htotal 0
  obtain ⟨r, _hr, ⟨L, c, hRc, hrc⟩, hmax⟩ := hp.exists_greatest hI
    (a * exp2 m + 1) ⟨_, hquot 0 c₀ hc₀, 0, c₀, hc₀, rfl⟩
  refine ⟨L, c, hRc, fun L' c' hRc' ↦ ?_⟩
  have hr : divM (exp2 m * c') (exp2 L') ≤ r :=
    hmax _ (hquot L' c' hRc') ⟨L', c', hRc', rfl⟩
  have hfloor := mul_divM_add_modM hI0 (a := exp2 m * c) (exp2_pos L)
  rw [hrc] at hfloor
  have hlower : exp2 L * r ≤ exp2 m * c := le_self_add.trans hfloor.le
  have hupper : exp2 m * c' < exp2 L' * (r + 1) := by
    calc
      exp2 m * c' = exp2 L' * divM (exp2 m * c') (exp2 L') +
          modM (exp2 m * c') (exp2 L') :=
        (mul_divM_add_modM hI0 (exp2_pos L')).symm
      _ < exp2 L' * divM (exp2 m * c') (exp2 L') + exp2 L' :=
        add_lt_add_right (modM_lt hI0 (exp2_pos L')) _
      _ ≤ exp2 L' * r + exp2 L' :=
        add_le_add (mul_le_mul_of_nonneg_left hr zero_le) le_rfl
      _ = exp2 L' * (r + 1) := by ring
  calc
    exp2 m * c' * exp2 L < exp2 L' * (r + 1) * exp2 L :=
      mul_lt_mul_of_pos_right hupper (exp2_pos L)
    _ = exp2 L' * (exp2 L * r) + exp2 L * exp2 L' := by ring
    _ ≤ exp2 L' * (exp2 m * c) + exp2 L * exp2 L' :=
      add_le_add_left (mul_le_mul_of_nonneg_left hlower zero_le) _
    _ = exp2 m * c * exp2 L' + exp2 L * exp2 L' := by ring

end Pigeonhole_Principle
