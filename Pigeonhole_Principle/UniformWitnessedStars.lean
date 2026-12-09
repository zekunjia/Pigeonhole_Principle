module

public import Pigeonhole_Principle.UniformColorFamilies
public import Pigeonhole_Principle.GeneralizedStageBounds
public import Pigeonhole_Principle.FinitePartition

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n p : ℕ} {M : Type*} [ExpArith M]

namespace PresentedColoring

def WitnessedSubset (P : PresentedColoring n M) (x Y₀ k : M) : Prop :=
  ∃ i < 2, ∃ Y < exp2 P.bound, cardMask P.bound Y = k ∧
    MaskSubset P.bound Y Y₀ ∧ ∃ K Z : M, Z < exp2 (K * P.bound) ∧
      ∀ y < P.bound, bitM Y y = 1 → P.Witness x y i (seqAt K Z y)

theorem WitnessedSubset.hasWitnessedStar {P : PresentedColoring n M}
    {x Y₀ k R O B : M} (h : P.WitnessedSubset x Y₀ k)
    (hY : ∀ y < P.bound, bitM Y₀ y = 1 →
      OutEdge P.bound R O x y ∧ P.Unresolved B x y) :
    ∃ i < 2, P.HasWitnessedStar R O B x k i := by
  obtain ⟨i, hi, Y, hYlt, hcard, hsub, K, Z, hZ, hw⟩ := h
  exact ⟨i, hi, Y, hYlt, hcard, K, Z, hZ, fun y hy hYy ↦
    ⟨(hY y hy (hsub y hy hYy)).1, (hY y hy (hsub y hy hYy)).2, hw y hy hYy⟩⟩

end PresentedColoring

theorem uniform_witnessedSubset_bound (hI : ModelsFirstOrderISigma n M)
    (hG : ModelsGPHP (n + 1) M) (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (k : M) :
    ∃ d : M, 0 < d ∧ ∀ (v : Fin p → M) (s A : M) (hA : A < exp2 s),
      let P := PresentedColoring.ofFormula ρ hρ v s A hA
      P.Presents → ∀ x < s, bitM A x = 1 → ∀ Y₀ < exp2 s,
        d ≤ cardMask s Y₀ →
        (∀ y < s, bitM Y₀ y = 1 → bitM A y = 1 ∧ x ≠ y) →
          P.WitnessedSubset x Y₀ k := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hR := pi_packedStarWitness hI0 ρ hρ
  obtain ⟨d, hd, hlarge⟩ := uniform_large_stage_of_gphp hI hG hR (2 * k)
  refine ⟨d, hd, fun v s A hA ↦ ?_⟩
  let P := PresentedColoring.ofFormula ρ hρ v s A hA
  dsimp only
  intro hP x hx hAx Y₀ hY₀ hcard hsub
  obtain ⟨q, hq⟩ := exists_packedParameters hI0 v
  let q' := mPair q x
  have hrel (y z : M) : PackedStarWitness ρ q' y z ↔
      mUnpair1 z < 2 ∧ P.Witness x y (mUnpair1 z) (mUnpair2 z) :=
    packedStarWitness_iff hI0 P q hq x y z
  have htotal : ∀ y < s, bitM Y₀ y = 1 → ∃ z, PackedStarWitness ρ q' y z := by
    intro y hy hYy
    obtain ⟨i, hi, z, hz⟩ := hP.exists_witness hx hy hAx
      (hsub y hy hYy).1 (hsub y hy hYy).2
    refine ⟨mPair i z, (hrel y _).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using ⟨hi, hz⟩
  obtain ⟨W, D, _hD, hDmem, hDcard⟩ := hlarge q' s Y₀ hY₀ hcard htotal
  have hRq := hR.specialize_family q'
  have hguard : PiDefinable n (fun w : Fin 2 → M ↦
      bitM D (w 0) = 1 → PackedStarWitness ρ q' (w 0) (w 1)) :=
    hRq.guard_delta0 ((Delta0Function.bit hI0 (.const D) (.var 0)).eq (.const 1))
  obtain ⟨C, _hC, hCrow⟩ := hguard.exists_seq_code hI W s (by
    intro y hy
    by_cases hDy : bitM D y = 1
    · obtain ⟨z, hz, hRz⟩ := ((hDmem y hy).mp hDy).2
      exact ⟨z, lt_trans hz (lt_exp2 W), fun _ ↦ hRz⟩
    · exact ⟨0, exp2_pos W, fun h ↦ (hDy h).elim⟩)
  have hcolorFn : Delta0Function (fun w : Fin 1 → M ↦
      mUnpair1 (seqAt W C (w 0))) :=
    .unpairLeft hI0 (.seqEntry hI0 (.const W) (.const C) (.var 0))
  obtain ⟨I, _hIcode, hIrow⟩ := hcolorFn.exists_seq_code hI0 W s (by
    intro y _hy
    exact lt_of_le_of_lt (mUnpair1_le hI0 _) (seqAt_lt hI0 W C y))
  have hcolours : ∀ y < s, bitM D y = 1 → seqAt W I y < 2 := by
    intro y hy hDy
    rw [hIrow y hy]
    exact ((hrel y _).mp (hCrow y hy hDy)).1
  obtain ⟨i, hi, Y, hY, hYcard, hYmem⟩ :=
    exists_monochromatic_subset_of_mul_le hI0 s D W I 2 k
      ExpArith.two_pos hDcard.le hcolours
  have hwitnessFn : Delta0Function (fun w : Fin 1 → M ↦
      mUnpair2 (seqAt W C (w 0))) :=
    .unpairRight hI0 (.seqEntry hI0 (.const W) (.const C) (.var 0))
  obtain ⟨Z, hZ, hZrow⟩ := hwitnessFn.exists_seq_code hI0 W s (by
    intro y _hy
    exact lt_of_le_of_lt (mUnpair2_le hI0 _) (seqAt_lt hI0 W C y))
  refine ⟨i, hi, Y, hY, hYcard, ?_, W, Z, hZ, ?_⟩
  · intro y hy hYy
    exact ((hDmem y hy).mp (hYmem y hy hYy).1).1
  · intro y hy hYy
    have hw := ((hrel y _).mp (hCrow y hy (hYmem y hy hYy).1)).2
    change P.Witness x y (mUnpair1 (seqAt W C y)) (mUnpair2 (seqAt W C y)) at hw
    have hci : mUnpair1 (seqAt W C y) = i :=
      (hIrow y hy).symm.trans (hYmem y hy hYy).2
    have hzi : seqAt W Z y = mUnpair2 (seqAt W C y) := hZrow y hy
    rw [hci, ← hzi] at hw
    exact hw

end Pigeonhole_Principle
