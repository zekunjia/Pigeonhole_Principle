module

public import Pigeonhole_Principle.ThinningPatternHomogenization
public import Pigeonhole_Principle.ThinningSequenceSets
public import Pigeonhole_Principle.ThinningNumericalBounds

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_pattern_homogeneous_spaced (hI0 : ModelsISigma 0 M ∅)
    (G : Fin 3 → (Fin 3 → M) → M) (hG : ∀ c, Delta0Function (G c))
    (B V k t u : M) (hu : 5 * t + 10 ≤ u)
    (hsize : ramseyBound 4 u (exp2 (2304 * pairIndexBound k)) ≤ cardMask B V) :
    ∃ Y < exp2 B, ∃ W < exp2 B,
      cardMask B Y = 5 * t + 8 ∧ cardMask B W = t ∧
      (maskSet B Y ⊆ maskSet B V) ∧ Spaced (maskSet B Y) (maskSet B W) ∧
      PatternHomogeneous (component (boundedComponentFamily G k)) (maskSet B Y) := by
  obtain ⟨C, hC, hCb, htable⟩ := exists_equality_table_color hI0 G hG k
  obtain ⟨i, _hi, c, hhom, hmem⟩ := coded_ramsey_in_mask hI0 (by decide : 0 < (4 : ℕ))
    C hC B V u (exp2 (2304 * pairIndexBound k)) (exp2_pos _) hCb hsize
  have hyu : 5 * t + 8 < u :=
    (add_lt_add_right (by norm_num : (8 : M) < 10) (5 * t)).trans_le hu
  have hzu : 5 * t + 9 < u :=
    (add_lt_add_right (by norm_num : (9 : M) < 10) (5 * t)).trans_le hu
  have hb : ∀ j < 5 * t + 8, seqAt B c j < B :=
    fun j hj ↦ hhom.2.1 j (hj.trans hyu)
  have hinc : ∀ j l : M, j < l → l < 5 * t + 8 → seqAt B c j < seqAt B c l :=
    fun j l hjl hl ↦ hhom.2.2.1 j l hjl (hl.trans hyu)
  obtain ⟨Y, hY, W, hW, hYcard, hWcard, hspaced, hYs, _hWs⟩ :=
    exists_spaced_sequence_images hI0 B B c t hb hinc
  let Z : Set M := {x | ∃ j < u, seqAt B c j = x}
  have hYZ : maskSet B Y ⊆ Z := by
    intro x hx
    obtain ⟨j, hj, he⟩ := (hYs x hx.1).mp hx.2
    exact ⟨j, hj.trans hyu, he⟩
  have hYV : maskSet B Y ⊆ maskSet B V := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := hYZ hx
    exact ⟨hhom.2.1 j hj, hmem j hj⟩
  have hpattern : PatternHomogeneous (component (boundedComponentFamily G k)) (maskSet B Y) := by
    apply patternHomogeneous_of_four_tables G k C htable
      (fun v w hv hw hvZ hwZ ↦
        (CodedHomogeneousSequence.color_of_image hhom v hv hvZ).trans
          (CodedHomogeneousSequence.color_of_image hhom w hw hwZ).symm) hYZ
      (show seqAt B c (5 * t + 8) ∈ Z from ⟨5 * t + 8, hyu, rfl⟩)
      (show seqAt B c (5 * t + 9) ∈ Z from ⟨5 * t + 9, hzu, rfl⟩)
      (hhom.2.2.1 _ _ (add_lt_add_right (by norm_num : (8 : M) < 9) (5 * t)) hzu)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (hYs x hx.1).mp hx.2
    exact hhom.2.2.1 j (5 * t + 8) hj hyu
  exact ⟨Y, hY, W, hW, hYcard, hWcard, hYV, hspaced, hpattern⟩

theorem exists_pattern_homogeneous_spaced_tower (hI1 : ModelsFirstOrderISigma 1 M)
    (G : Fin 3 → (Fin 3 → M) → M) (hG : ∀ c, Delta0Function (G c))
    (B V labels t : M) (ht : ∀ m : ℕ, (m : M) < t) (h k : ℕ)
    (hlabels : labels ≤ (k : M) * t ^ (2 * h))
    (hsize : towerM hI1 12 t ≤ cardMask B V) :
    ∃ Y < exp2 B, ∃ W < exp2 B,
      cardMask B Y = 5 * t + 8 ∧ cardMask B W = t ∧
      (maskSet B Y ⊆ maskSet B V) ∧ Spaced (maskSet B Y) (maskSet B W) ∧
      PatternHomogeneous (component (boundedComponentFamily G labels)) (maskSet B Y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  let u := towerM hI1 4 t
  have hu : ∀ m : ℕ, (m : M) < u := fun m ↦ (ht m).trans_le (le_towerM hI1 4 t)
  have h1 : (1 : M) ≤ u := by simpa only [Nat.cast_one] using (hu 1).le
  have hexp : 2304 * pairIndexBound labels ≤ u ^ 3 := by
    apply (thinning_nat_mul_pairIndexBound_le_exp2 hI0 ht 2304 h k hlabels).trans
    apply (exp2_le_tower_of_height_pos hI1 (by norm_num : (1 : M) ≤ 4) t).trans
    simpa only [pow_one] using pow_le_pow_right' h1 (by decide : (1 : ℕ) ≤ 3)
  have hramsey := ramseyBound_four_le_tower_eight hI1 hu (exp2_mono hexp)
  apply exists_pattern_homogeneous_spaced hI0 G hG B V labels t u
    (thinning_spacing_size hI1 ht)
  apply hramsey.trans
  have he : towerM hI1 8 u = towerM hI1 12 t := by
    dsimp only [u]
    rw [← towerM_add]
    norm_num
  exact he ▸ hsize

end Pigeonhole_Principle.Thinning
