module

public import Pigeonhole_Principle.BinaryInterleavingCounts

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem interleave_card_bound (hI0 : ModelsISigma 0 M ∅) (n D p B : M)
    (hbound : ∀ u < exp2 n, ∀ C < exp2 (exp2 n),
      (∀ v < exp2 n, bitM C v = 1 ↔ bitM D (interleaveValue n u v) = 1) →
        p * cardMask (exp2 n) C ≤ B) :
    p * cardMask (exp2 (2 * n)) D ≤ exp2 n * B := by
  obtain ⟨C, F, _hC, hF, hCb, hCs, hsF, hFD⟩ := exists_interleave_fiber_sum hI0 n D
  have h := IsInternalSum.mono hI0 (F := fun x ↦ p * F x) (G := fun x ↦ x * B)
    ((Delta0Function.const p).mul hF) ((Delta0Function.var 0).mul (.const B))
    (hsF.mul_left p) (IsInternalSum.constant (exp2 n) B)
    (fun u hu ↦ hbound u hu (C u) (hCb u) (hCs u)) (exp2 n) le_rfl
  simpa only [hFD] using h

theorem interleave_density_bound (hI0 : ModelsISigma 0 M ∅) (n D p : M)
    (hbound : ∀ u < exp2 n, ∀ C < exp2 (exp2 n),
      (∀ v < exp2 n, bitM C v = 1 ↔ bitM D (interleaveValue n u v) = 1) →
        p * cardMask (exp2 n) C ≤ exp2 n) :
    p * cardMask (exp2 (2 * n)) D ≤ exp2 (2 * n) := by
  have h := interleave_card_bound hI0 n D p (exp2 n) hbound
  simpa only [← exp2_add, ← two_mul] using h

theorem interleave_rectangle_card (hI0 : ModelsISigma 0 M ∅) {n A B D : M}
    (hD : ∀ w < exp2 (2 * n), bitM D w = 1 ↔
      bitM A (columnValue 0 n w) = 1 ∧ bitM B (columnValue 1 n w) = 1) :
    cardMask (exp2 (2 * n)) D = cardMask (exp2 n) A * cardMask (exp2 n) B := by
  obtain ⟨C, F, _hC, hF, _hCb, hCs, hsF, hFD⟩ := exists_interleave_fiber_sum hI0 n D
  have hrow (u : M) (hu : u < exp2 n) :
      cardMask (exp2 n) (C u) = bitM A u * cardMask (exp2 n) B := by
    have hbits (v : M) (hv : v < exp2 n) :
        bitM (C u) v = 1 ↔ bitM A u = 1 ∧ bitM B v = 1 := by
      rw [hCs u v hv, hD _ (interleaveValue_lt hI0 _ _ _),
        columnValue_interleaveValue_even hI0 hu, columnValue_interleaveValue_odd hI0 hv]
    rcases bitM_eq_zero_or_one hI0 A u with hAu | hAu
    · rw [hAu, zero_mul]
      apply cardMask_eq_zero_of_no_bits hI0
      intro v hv hCv
      exact zero_ne_one (hAu.symm.trans ((hbits v hv).mp hCv).1)
    · rw [hAu, one_mul]
      apply cardMask_congr hI0
      intro v hv
      apply bitM_eq_of_one_iff hI0
      simpa only [hAu, true_and] using hbits v hv
  have hsum := IsInternalSum.congr hI0 (F := F)
    (G := fun x ↦ cardMask (exp2 n) B * cardMask x A) hF
    ((Delta0Function.const (cardMask (exp2 n) B)).mul (.card hI0 (.var 0) (.const A)))
    hsF ((IsInternalSum.card hI0 (exp2 n) A).mul_left (cardMask (exp2 n) B))
    (fun u hu ↦ (hrow u hu).trans (mul_comm _ _)) (exp2 n) le_rfl
  rw [hFD] at hsum
  exact hsum.trans (mul_comm _ _)

end Pigeonhole_Principle.BinaryString
