module

public import Pigeonhole_Principle.RandomBlockIncidence
public import Pigeonhole_Principle.CodedMaskDifferences

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_good_label_half (hI0 : ModelsISigma 0 M ∅)
    (I W S m : M) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hW : 0 < cardMask I W)
    (hrows : ∀ i < I, bitM W i = 1 → cardMask S (G i) ≤ m)
    (hsmall : 2 * m < S) :
    ∃ l < S, ∃ E < exp2 I, cardMask I W ≤ 2 * cardMask I E ∧
      ∀ i < I, bitM E i = 1 ↔ bitM W i = 1 ∧ bitM (G i) l ≠ 1 := by
  classical
  obtain ⟨C, _hC, _hCb, hCbits, B, _hB, hBc, hBbits⟩ :=
    exists_majority_bad_mask hI0 I W S m G hG hW hrows
  have hmiss : ∃ l < S, bitM B l ≠ 1 := by
    by_contra hn
    have hall : ∀ l < S, bitM B l = 1 := by
      intro l hl
      by_contra hb
      exact hn ⟨l, hl, hb⟩
    have heq := cardMask_eq_endpoint_of_all_bits hI0 S B hall
    rw [heq] at hBc
    exact not_lt_of_ge hBc hsmall
  obtain ⟨l, hl, hBl⟩ := hmiss
  have hhalf : 2 * cardMask I (C l) ≤ cardMask I W := by
    exact not_lt.mp (fun hh ↦ hBl ((hBbits l hl).mpr hh))
  have hsub : MaskSubset I (C l) W := by
    intro i hi hCi
    rcases bitM_eq_zero_or_one hI0 W i with hz | ho
    · have hc := hCbits l i hi
      rw [hCi, hz, zero_mul] at hc
      exact (one_ne_zero hc).elim
    · exact ho
  obtain ⟨E, hE⟩ := exists_maskDifference hI0 I W (C l)
  have hpart := hE.card hI0 hsub
  refine ⟨l, hl, E, hE.1, ?_, ?_⟩
  · have hce : cardMask I (C l) ≤ cardMask I E := by
      apply (add_le_add_iff_left (cardMask I (C l))).mp
      simpa only [two_mul, ← hpart] using hhalf
    calc
      cardMask I W = cardMask I (C l) + cardMask I E := hpart.symm
      _ ≤ cardMask I E + cardMask I E := add_le_add hce le_rfl
      _ = 2 * cardMask I E := (two_mul _).symm
  · intro i hi
    rw [hE.2 i hi]
    apply and_congr_right
    intro hWi
    rw [hCbits l i hi, hWi, one_mul]

theorem exists_half_children_of_nonmajority (hI0 : ModelsISigma 0 M ∅)
    (I W l : M) (G : M → M)
    (_hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (C : M) (hC : ∀ i < I, bitM C i = bitM W i * bitM (G i) l)
    (hhalf : 2 * cardMask I C ≤ cardMask I W) :
    ∃ E < exp2 I, cardMask I W ≤ 2 * cardMask I E ∧
      ∀ i < I, bitM E i = 1 ↔ bitM W i = 1 ∧ bitM (G i) l ≠ 1 := by
  have hsub : MaskSubset I C W := by
    intro i hi hCi
    rcases bitM_eq_zero_or_one hI0 W i with hz | ho
    · have hc := hC i hi
      rw [hCi, hz, zero_mul] at hc
      exact (one_ne_zero hc).elim
    · exact ho
  obtain ⟨E, hE⟩ := exists_maskDifference hI0 I W C
  have hpart := hE.card hI0 hsub
  have hce : cardMask I C ≤ cardMask I E := by
    apply (add_le_add_iff_left (cardMask I C)).mp
    simpa only [two_mul, ← hpart] using hhalf
  have hEhalf : cardMask I W ≤ 2 * cardMask I E := by
    calc
      cardMask I W = cardMask I C + cardMask I E := hpart.symm
      _ ≤ cardMask I E + cardMask I E := add_le_add hce le_rfl
      _ = 2 * cardMask I E := (two_mul _).symm
  refine ⟨E, hE.1, hEhalf, fun i hi ↦ ?_⟩
  rw [hE.2 i hi]
  exact and_congr_right fun hWi ↦ by rw [hC i hi, hWi, one_mul]

theorem polynomial_mass_after_factor {S k N N' D : M} {n : ℕ}
    (hk : k ≤ S) (hN : N ≤ k * N') (hD : D ≤ S ^ n * N) :
    D ≤ S ^ (n + 1) * N' := by
  calc
    D ≤ S ^ n * N := hD
    _ ≤ S ^ n * (k * N') := mul_le_mul_of_nonneg_left hN zero_le
    _ ≤ S ^ n * (S * N') := by gcongr
    _ = S ^ (n + 1) * N' := by rw [pow_succ, mul_assoc]

theorem polynomial_mass_after_matching {S N N' D : M} {n : ℕ}
    (hS : 2 ≤ S) (hN : N ≤ 2 * S * N') (hD : D ≤ S ^ n * N) :
    D ≤ S ^ (n + 2) * N' := by
  calc
    D ≤ S ^ n * N := hD
    _ ≤ S ^ n * (2 * S * N') := mul_le_mul_of_nonneg_left hN zero_le
    _ ≤ S ^ n * (S * S * N') := by gcongr
    _ = S ^ (n + 2) * N' := by rw [pow_succ S (n + 1), pow_succ S n]; ring

end Pigeonhole_Principle.RandomBlock
