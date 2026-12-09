module

public import Pigeonhole_Principle.OracleHierarchy
public import Pigeonhole_Principle.WeightAveragingDivision

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

def DyadicGoodLevel (R : M → M → Prop) (m L c : M) : Prop :=
  R L c ∧ ∀ L' : M, L ≤ L' → ∀ c' : M, R L' c' →
    exp2 m * c * exp2 L' ≤ exp2 m * c' * exp2 L + exp2 L * exp2 L'

theorem exists_good_level_of_sigma1
    (hI : ModelsOracleISigma 1 M Z) {R : M → M → Prop}
    (hR : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (htotal : ∀ L : M, ∃ c : M, R L c) (m : M) :
    ∃ L c : M, DyadicGoodLevel R m L c := by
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
  obtain ⟨c₀, hc₀⟩ := htotal 0
  obtain ⟨r, ⟨L, c, hRc, hrc⟩, hmin⟩ := hp.exists_least hI
    ⟨divM (exp2 m * c₀) (exp2 0), 0, c₀, hc₀, rfl⟩
  refine ⟨L, c, hRc, fun L' _hLL' c' hRc' ↦ ?_⟩
  have hr : r ≤ divM (exp2 m * c') (exp2 L') := by
    apply le_of_not_gt
    intro hlt
    exact hmin _ hlt ⟨L', c', hRc', rfl⟩
  have hfloor := mul_divM_add_modM hI0 (a := exp2 m * c) (exp2_pos L)
  rw [hrc] at hfloor
  have hupper : exp2 m * c < exp2 L * (r + 1) := by
    calc
      exp2 m * c = exp2 L * r + modM (exp2 m * c) (exp2 L) := hfloor.symm
      _ < exp2 L * r + exp2 L := add_lt_add_right (modM_lt hI0 (exp2_pos L)) _
      _ = exp2 L * (r + 1) := by ring
  have hlower : exp2 L' * r ≤ exp2 m * c' := by
    calc
      exp2 L' * r ≤ exp2 L' * divM (exp2 m * c') (exp2 L') :=
        mul_le_mul_of_nonneg_left hr zero_le
      _ ≤ exp2 L' * divM (exp2 m * c') (exp2 L') + modM (exp2 m * c') (exp2 L') :=
        le_self_add
      _ = exp2 m * c' := mul_divM_add_modM hI0 (exp2_pos L')
  apply le_of_lt
  calc
    exp2 m * c * exp2 L' < exp2 L * (r + 1) * exp2 L' :=
      mul_lt_mul_of_pos_right hupper (exp2_pos L')
    _ = exp2 L * (exp2 L' * r) + exp2 L * exp2 L' := by ring
    _ ≤ exp2 L * (exp2 m * c') + exp2 L * exp2 L' :=
      add_le_add_left (mul_le_mul_of_nonneg_left hlower zero_le) _
    _ = exp2 m * c' * exp2 L + exp2 L * exp2 L' := by ring

end Pigeonhole_Principle
