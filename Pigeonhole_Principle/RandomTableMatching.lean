module

public import Pigeonhole_Principle.RandomTableThinMatches
public import Pigeonhole_Principle.RandomTableAvoidanceTargets
public import Pigeonhole_Principle.RandomTableDensityBounds
public import Pigeonhole_Principle.RandomBlockPruning

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_table_matching_bad_mask (hI0 : ModelsISigma 0 M ∅)
    (K F : M) (n : ℕ) (h : M → M)
    (hy : ∀ m : ℕ, (m : M) < exp2 K)
    (hh : Delta0Function (fun v : Fin 1 → M ↦ h (v 0)))
    (hbound : ∀ g < exp2 (K * (exp2 K) ^ 4), bitM F g = 1 → h g < exp2 K)
    (hdensity : exp2 (K * (exp2 K) ^ 4) ≤
      ((exp2 K) ^ 4) ^ n * cardMask (exp2 (K * (exp2 K) ^ 4)) F) :
    ∃ C : M → M, Delta0Function (fun v : Fin 1 → M ↦ C (v 0)) ∧
      (∀ r, C r < exp2 (exp2 (K * (exp2 K) ^ 4))) ∧
      (∀ r g, g < exp2 (K * (exp2 K) ^ 4) →
        (bitM (C r) g = 1 ↔ bitM F g = 1 ∧ seqAt K g r = h g)) ∧
      ∃ B < exp2 ((exp2 K) ^ 4), cardMask ((exp2 K) ^ 4) B < (exp2 K) ^ 2 ∧
        (∀ r < (exp2 K) ^ 4, bitM B r = 1 ↔
          (2 * (exp2 K) ^ 4) * cardMask (exp2 (K * (exp2 K) ^ 4)) (C r) <
            cardMask (exp2 (K * (exp2 K) ^ 4)) F) ∧
        ∀ r < (exp2 K) ^ 4, bitM B r ≠ 1 → exp2 (K * (exp2 K) ^ 4) ≤
          ((exp2 K) ^ 4) ^ (n + 2) * cardMask (exp2 (K * (exp2 K) ^ 4)) (C r) := by
  let y : M := exp2 K
  let S : M := y ^ 4
  let I : M := exp2 (K * S)
  have hSpos : 0 < S := pow_pos (exp2_pos K) _
  have hy1 : 1 ≤ y := by simpa only [Nat.cast_one] using (hy 1).le
  have hS2 : (2 : M) ≤ S := by
    calc
      2 ≤ y := by simpa only [Nat.cast_ofNat] using (hy 2).le
      _ = y ^ 1 := (pow_one _).symm
      _ ≤ y ^ 4 := pow_le_pow_right' hy1 (by omega)
  obtain ⟨C, hC, hCb, hCs, B, hBb, hBs, W, _hWb, hhalf, hWs⟩ :=
    exists_thin_matching_avoidance hI0 K I F S hSpos h hh
  have hWbound : ∀ g < I, bitM W g = 1 → h g < y := by
    intro g hg hWg
    exact hbound g hg ((hWs g hg).mp hWg).1
  have hWavoid : ∀ g < I, bitM W g = 1 → TableAvoid K B (h g) S g := by
    intro g hg hWg
    exact ((hWs g hg).mp hWg).2
  have hcount := tableAvoid_target_card hI0 K B S W h hWbound hWavoid
  have hBcard : cardMask S B < y ^ 2 :=
    avoided_positions_lt_square hI0 hy (exp2_pos (K * S)) n hdensity hhalf hcount
  refine ⟨C, hC, hCb, hCs, B, hBb, hBcard, hBs, fun r hr hBr ↦ ?_⟩
  apply polynomial_mass_after_matching hS2 _ hdensity
  exact le_of_not_gt (fun hthin ↦ hBr ((hBs r hr).mpr hthin))

end Pigeonhole_Principle.RandomBlock
