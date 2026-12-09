module

public import Pigeonhole_Principle.OracleTreeGoodLevels
public import Pigeonhole_Principle.OracleCollection

@[expose] public section

namespace Pigeonhole_Principle.BinaryTree

open ExpArith BinaryString

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem levelMask_definable (hI0 : ModelsISigma 0 M ∅)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1))) :
    OracleDelta0Definable Z (fun v : Fin 3 → M ↦ IsLevelMask (T (v 0)) (v 1) (v 2)) := by
  have ht : OracleDelta0Definable Z (fun v : Fin 4 → M ↦ T (v 0) (mk (v 1) (v 3))) :=
    hT.comp ![fun v : Fin 4 → M ↦ v 0, fun v ↦ mk (v 1) (v 3)]
      (by intro j; fin_cases j
          · exact .var 0
          · exact .pair hI0 (.var 1) (.var 3))
  have hb : OracleDelta0Definable Z (fun v : Fin 4 → M ↦ bitM (v 2) (v 3) = 1) :=
    .of_delta0 ((Delta0Function.bit hI0 (.var 2) (.var 3)).eq (.const 1))
  have hall := (hb.iff ht).bounded_all (TermDefinable.var 1).exp2
  have hbound : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ v 2 < exp2 (exp2 (v 1))) :=
    .of_delta0 ((Delta0Function.var 2).lt (Delta0Function.var 1).exp2.exp2)
  exact (hbound.and hall).congr (fun _ ↦ Iff.rfl)

theorem exists_levelMask_of_delta0 (hI : ModelsOracleISigma 0 M Z)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1))) (e L : M) :
    ∃ A : M, IsLevelMask (T e) L A := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI)
  have hp : OracleDelta0Definable Z (fun v : Fin 1 → M ↦ T e (mk L (v 0))) :=
    hT.comp ![fun _ : Fin 1 → M ↦ e, fun v ↦ mk L (v 0)]
      (by intro j; fin_cases j
          · exact .const e
          · exact .pair hI0 (.const L) (.var 0))
  exact hp.exists_bitmask hI (exp2 L)

def BelowThreshold (T : M → M → Prop) (e m b L : M) : Prop :=
  ∃ A < exp2 (exp2 L), IsLevelMask (T e) L A ∧
    exp2 m * cardMask (exp2 L) A < b * exp2 L

theorem belowThreshold_definable (hI0 : ModelsISigma 0 M ∅)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1))) :
    OracleDelta0Definable Z (fun v : Fin 4 → M ↦
      BelowThreshold T (v 0) (v 1) (v 2) (v 3)) := by
  have hm : OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      IsLevelMask (T (v 0)) (v 3) (v 4)) :=
    (levelMask_definable hI0 hT).reindex ![0, 3, 4]
  have hc : Delta0Function (fun v : Fin 5 → M ↦ cardMask (exp2 (v 3)) (v 4)) :=
    .card hI0 (Delta0Function.var 3).exp2 (.var 4)
  have hi : OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      exp2 (v 1) * cardMask (exp2 (v 3)) (v 4) < v 2 * exp2 (v 3)) :=
    .of_delta0 (((Delta0Function.var 1).exp2.mul hc).lt
      ((Delta0Function.var 2).mul (Delta0Function.var 3).exp2))
  exact ((hm.and hi).bounded_ex (TermDefinable.var 3).exp2.exp2).congr (fun _ ↦ Iff.rfl)

theorem belowThreshold_iff_mask (hI0 : ModelsISigma 0 M ∅)
    {T : M → M → Prop} {e m b L A : M} (hA : IsLevelMask (T e) L A) :
    BelowThreshold T e m b L ↔ exp2 m * cardMask (exp2 L) A < b * exp2 L := by
  constructor
  · rintro ⟨B, _hB, hm, hi⟩
    rwa [hm.card_eq hI0 hA] at hi
  · exact fun hi ↦ ⟨A, hA.1, hA, hi⟩

theorem BelowThreshold.mono (hI0 : ModelsISigma 0 M ∅)
    {T : M → M → Prop} (htree : ∀ e : M, IsTree (T e))
    (hlevels : ∀ e L : M, ∃ A : M, IsLevelMask (T e) L A)
    {e m b L L' : M} (h : BelowThreshold T e m b L) (hLL' : L ≤ L') :
    BelowThreshold T e m b L' := by
  obtain ⟨A, _hAb, hA, hi⟩ := h
  obtain ⟨B, hB⟩ := hlevels e L'
  apply (belowThreshold_iff_mask hI0 hB).mpr
  apply (mul_lt_mul_iff_right₀ (exp2_pos L)).mp
  have hmono := level_density_mono hI0 (htree e) hLL' hA hB
  calc
    exp2 L * (exp2 m * cardMask (exp2 L') B) =
        exp2 m * (exp2 L * cardMask (exp2 L') B) := by ring
    _ ≤ exp2 m * (exp2 L' * cardMask (exp2 L) A) :=
      mul_le_mul_of_nonneg_left hmono zero_le
    _ = exp2 L' * (exp2 m * cardMask (exp2 L) A) := by ring
    _ < exp2 L' * (b * exp2 L) := mul_lt_mul_of_pos_left hi (exp2_pos L')
    _ = exp2 L * (b * exp2 L') := by ring

end Pigeonhole_Principle.BinaryTree
