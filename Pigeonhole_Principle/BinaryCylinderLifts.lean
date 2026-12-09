module

public import Pigeonhole_Principle.CodedPartitionSums

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

def IsLevelLiftMask (l C L A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ u < exp2 L,
    bitM A u = 1 ↔ ∃ v < exp2 l, bitM C v = 1 ∧ Prefix (mk l v) (mk L u)

theorem exists_levelLiftMask (hI0 : ModelsISigma 0 M ∅) (l C L : M) :
    ∃ A : M, IsLevelLiftMask l C L A := by
  have hp : Delta0Definable (fun w : Fin 2 → M ↦ Prefix (mk l (w 1)) (mk L (w 0))) :=
    (prefix_definable hI0).comp ![fun w ↦ mk l (w 1), fun w ↦ mk L (w 0)]
      (by intro j; fin_cases j
          · exact .pair hI0 (.const l) (.var 1)
          · exact .pair hI0 (.const L) (.var 0))
  have hbits : Delta0Definable (fun w : Fin 2 → M ↦ bitM C (w 1) = 1) :=
    (Delta0Function.bit hI0 (.const C) (.var 1)).eq (.const 1)
  exact ((hbits.and hp).bounded_ex (.const (exp2 l))).exists_bitmask hI0 (exp2 L)

theorem levelLift_card (hI0 : ModelsISigma 0 M ∅) {l C L A : M}
    (hl : l ≤ L) (hA : IsLevelLiftMask l C L A) :
    cardMask (exp2 L) A = exp2 (subM L l) * cardMask (exp2 l) C := by
  have hp : Delta0Definable (fun w : Fin 2 → M ↦ Prefix (mk l (w 0)) (mk L (w 1))) :=
    (prefix_definable hI0).comp ![fun w ↦ mk l (w 0), fun w ↦ mk L (w 1)]
      (by intro j; fin_cases j
          · exact .pair hI0 (.const l) (.var 0)
          · exact .pair hI0 (.const L) (.var 1))
  have hbits : Delta0Definable (fun w : Fin 2 → M ↦ bitM C (w 0) = 1) :=
    (Delta0Function.bit hI0 (.const C) (.var 0)).eq (.const 1)
  obtain ⟨J, hJ, hJb, hJs⟩ := (hbits.and hp).exists_bitmask_function hI0 (exp2 L)
  have hJbits (v u : M) (hu : u < exp2 L) :
      bitM (J ![v]) u = 1 ↔ bitM C v = 1 ∧ Prefix (mk l v) (mk L u) := by
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hJs ![v] u hu
  have hJ' : Delta0Function (fun w : Fin 1 → M ↦ J ![w 0]) :=
    hJ.congr fun w ↦ congrArg J (by ext j; fin_cases j; rfl)
  have hcover : ∀ u < exp2 L, bitM A u = 1 ↔ ∃ v < exp2 l, bitM (J ![v]) u = 1 := by
    intro u hu
    exact (hA.2 u hu).trans (exists_congr fun v ↦ and_congr_right fun _ ↦ (hJbits v u hu).symm)
  have huniq : ∀ v < exp2 l, ∀ v' < exp2 l, ∀ u < exp2 L,
      bitM (J ![v]) u = 1 → bitM (J ![v']) u = 1 → v = v' := by
    intro v _hv v' _hv' u hu hvu hvu'
    have hp := ((hJbits v u hu).mp hvu).2
    have hp' := ((hJbits v' u hu).mp hvu').2
    have heq : mk l v = mk l v' := (hp.comparable hp').elim
      (fun h ↦ h.same_length hI0 (by rw [length_mk hI0, length_mk hI0]))
      (fun h ↦ (h.same_length hI0 (by rw [length_mk hI0, length_mk hI0])).symm)
    simpa only [value_mk hI0] using congrArg value heq
  obtain ⟨F, hF, hsF, heq⟩ := exists_partition_card_sum hI0 (exp2 L) (exp2 l) A
    (fun v ↦ J ![v]) hJ' hcover huniq
  have hrow (v : M) (hv : v < exp2 l) :
      cardMask (exp2 L) (J ![v]) = exp2 (subM L l) * bitM C v := by
    rcases bitM_eq_zero_or_one hI0 C v with hz | ho
    · rw [hz, mul_zero]
      apply cardMask_eq_zero_of_no_bits hI0
      intro u hu hJu
      exact zero_ne_one (hz.symm.trans ((hJbits v u hu).mp hJu).1)
    · rw [ho, mul_one]
      have hCyl : IsLevelCylinderMask (mk l v) L (J ![v]) :=
        ⟨hJb ![v], fun u hu ↦ (hJbits v u hu).trans (and_iff_right ho)⟩
      simpa only [length_mk hI0] using levelCylinder_card hI0 (valid_mk hI0 hv)
        (by simpa only [length_mk hI0] using hl) hCyl
  rw [← heq]
  exact IsInternalSum.congr hI0 (F := F)
    (G := fun x ↦ exp2 (subM L l) * cardMask x C) hF
    ((Delta0Function.const (exp2 (subM L l))).mul (.card hI0 (.var 0) (.const C)))
    hsF ((IsInternalSum.card hI0 (exp2 l) C).mul_left (exp2 (subM L l))) hrow _ le_rfl

theorem levelLift_scaled_card (hI0 : ModelsISigma 0 M ∅) {l C L A : M}
    (hl : l ≤ L) (hA : IsLevelLiftMask l C L A) :
    exp2 l * cardMask (exp2 L) A = exp2 L * cardMask (exp2 l) C := by
  rw [levelLift_card hI0 hl hA, ← mul_assoc, ← exp2_add, add_subM_cancel hl]

end Pigeonhole_Principle.BinaryString
