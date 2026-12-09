module

public import Pigeonhole_Principle.UniformWitnessedStars
public import Pigeonhole_Principle.BadBlockFamilies
public import Pigeonhole_Principle.BalancedSubsetCodes

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace PresentedColoring

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem Unresolved.of_le_cutoff {P : PresentedColoring n M} {B C x y : M}
    (h : P.Unresolved C x y) (hBC : B ≤ C) : P.Unresolved B x y := by
  rintro ⟨i, hi, z, hz, hw⟩
  exact h ⟨i, hi, z, lt_of_lt_of_le hz hBC, hw⟩

theorem HasUnresolvedNeighbours.of_le_cutoff {P : PresentedColoring n M}
    {R O B C x t : M} (h : P.HasUnresolvedNeighbours R O C x t) (hBC : B ≤ C) :
    P.HasUnresolvedNeighbours R O B x t := by
  obtain ⟨Y, hY, hcard, hgood⟩ := h
  exact ⟨Y, hY, hcard, fun y hy hYy ↦
    ⟨(hgood y hy hYy).1, (hgood y hy hYy).2.of_le_cutoff hBC⟩⟩

theorem HasUnresolvedNeighbours.of_le_size {P : PresentedColoring n M}
    {R O B x s t : M} (h : P.HasUnresolvedNeighbours R O B x s)
    (hI0 : ModelsISigma 0 M ∅) (hts : t ≤ s) :
    P.HasUnresolvedNeighbours R O B x t := by
  obtain ⟨Y, _hY, hcard, hgood⟩ := h
  obtain ⟨Z, hZ, hZcard, hZsub⟩ := BalancedSubset.exists_submask_card
    hI0 P.bound Y t (by simpa only [hcard] using hts)
  exact ⟨Z, hZ, hZcard, fun y hy hZy ↦ hgood y hy (hZsub y hy hZy)⟩

theorem HasWitnessedStar.of_le_cutoff {P : PresentedColoring n M}
    {R O B C x k i : M} (h : P.HasWitnessedStar R O C x k i) (hBC : B ≤ C) :
    P.HasWitnessedStar R O B x k i := by
  obtain ⟨Y, hY, hcard, K, Z, hZ, hgood⟩ := h
  exact ⟨Y, hY, hcard, K, Z, hZ, fun y hy hYy ↦
    ⟨(hgood y hy hYy).1, (hgood y hy hYy).2.1.of_le_cutoff hBC,
      (hgood y hy hYy).2.2⟩⟩

theorem exists_persistent_witnessedStar (P : PresentedColoring n M)
    {R O x k : M}
    (h : ∀ B : M, ∃ i < 2, P.HasWitnessedStar R O B x k i) :
    ∃ i < 2, ∀ B : M, P.HasWitnessedStar R O B x k i := by
  classical
  by_cases hzero : ∀ B : M, P.HasWitnessedStar R O B x k 0
  · exact ⟨0, ExpArith.two_pos, hzero⟩
  by_cases hone : ∀ B : M, P.HasWitnessedStar R O B x k 1
  · exact ⟨1, one_lt_two, hone⟩
  push Not at hzero hone
  obtain ⟨B₀, hB₀⟩ := hzero
  obtain ⟨B₁, hB₁⟩ := hone
  obtain ⟨i, hi, hstar⟩ := h (max B₀ B₁)
  rcases eq_zero_or_one_of_lt_two hi with rfl | rfl
  · exact (hB₀ (hstar.of_le_cutoff (le_max_left B₀ B₁))).elim
  · exact (hB₁ (hstar.of_le_cutoff (le_max_right B₀ B₁))).elim

theorem pi_noUnresolvedNeighbours (P : PresentedColoring n M)
    (hI : ModelsFirstOrderISigma n M) (R O B t : M) :
    PiDefinable n (fun w : Fin 1 → M ↦ ¬ P.HasUnresolvedNeighbours R O B (w 0) t) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨q, hq⟩ := exists_packedParameters hI0 P.values
  have hp := (sigma_packedHasUnresolvedNeighbours hI P.formula P.isPi).comp
    ![(fun _ : Fin 1 → M ↦ q), (fun _ ↦ P.bound), (fun _ ↦ R),
      (fun _ ↦ O), (fun _ ↦ B), (fun w ↦ w 0), (fun _ ↦ t)]
    (by intro j; fin_cases j
        · exact .const q
        · exact .const P.bound
        · exact .const R
        · exact .const O
        · exact .const B
        · exact .var 0
        · exact .const t)
  refine hp.not.congr fun w ↦ ?_
  change (¬ PackedHasUnresolvedNeighbours P.formula q P.bound R O B (w 0) t) ↔ _
  exact not_congr (packedHasUnresolvedNeighbours_iff P q hq R O B (w 0) t)

theorem exists_lowDegree_mask (P : PresentedColoring n M)
    (hI : ModelsFirstOrderISigma n M) (R O B t : M) :
    ∃ W < exp2 P.bound, ∀ x < P.bound,
      bitM W x = 1 ↔ bitM R x = 1 ∧ ¬ P.HasUnresolvedNeighbours R O B x t := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hp : PiDefinable n (fun w : Fin 1 → M ↦
      bitM R (w 0) = 1 ∧ ¬ P.HasUnresolvedNeighbours R O B (w 0) t) :=
    ((P.pi_noUnresolvedNeighbours hI R O B t).and_delta0
      ((Delta0Function.bit hI0 (.const R) (.var 0)).eq (.const 1))).congr
        (fun _ ↦ and_comm)
  exact hp.exists_bitmask hI P.bound

end PresentedColoring

end Pigeonhole_Principle
