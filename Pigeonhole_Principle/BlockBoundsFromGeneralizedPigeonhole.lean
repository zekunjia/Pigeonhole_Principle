module

public import Pigeonhole_Principle.WitnessBoundsForBlocks
public import Pigeonhole_Principle.DisjointBlockCounting
public import Pigeonhole_Principle.LowDegreeRamsey

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n p : ℕ} {M : Type*} [ExpArith M]

theorem blockSentence_of_gphp (hI : ModelsFirstOrderISigma n M)
    (hG : ModelsGPHP (n + 1) M) (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) :
    BlockSentence (M := M) ρ hρ := by
  classical
  intro a ha t k l ht _hk _hl
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨d₁, _hd₁, hWitnessed⟩ := uniform_witnessedSubset_bound hI hG ρ hρ k
  let tstar : M := max t d₁
  have htstar : 0 < tstar := lt_of_lt_of_le ht (le_max_left t d₁)
  let L : M := lowDegreeRamseyBound a tstar
  obtain ⟨D, _hD, hlarge⟩ :=
    uniform_large_stage_of_gphp hI hG (pi_badBlockWitness hI ρ hρ) L
  refine ⟨D, fun v s A hA ↦ ?_⟩
  let P := PresentedColoring.ofFormula ρ hρ v s A hA
  dsimp only
  intro hP hno
  change P.BlockConclusion D t k l
  intro R _hR hRsub O hOrient X hX
  obtain ⟨q, hq⟩ := exists_packedParameters hI0 v
  obtain ⟨q', hq'⟩ := exists_packedParameters hI0 ![q, s, R, O, tstar, X]
  have hrel (j B : M) : BadBlockWitness ρ q' j B ↔
      ∃ x < s, bitM (seqAt s X j) x = 1 ∧
        ¬ P.HasUnresolvedNeighbours R O B x tstar :=
    badBlockWitness_iff P q q' R O tstar X hq hq' j B
  have hnotTotal : ¬ (∀ j < D, ∃ B : M, BadBlockWitness ρ q' j B) := by
    intro htotal
    obtain ⟨F, hF, hFcard, _hFfull⟩ := exists_full_mask hI0 D
    obtain ⟨B, J, _hJ, hJbits, hJlarge⟩ :=
      hlarge q' D F hF hFcard.ge (fun j hj _ ↦ htotal j hj)
    obtain ⟨W, _hW, hWbits⟩ := P.exists_lowDegree_mask hI R O B tstar
    have hWsub : MaskSubset s W R := fun x hx hWx ↦ ((hWbits x hx).mp hWx).1
    have hWlow : ∀ x < s, bitM W x = 1 →
        ¬ P.HasUnresolvedNeighbours R O B x tstar :=
      fun x hx hWx ↦ ((hWbits x hx).mp hWx).2
    have hWcard : cardMask s W ≤ L :=
      P.lowDegree_card_le hI hno ha htstar hRsub hOrient hWsub hWlow
    have hhit : ∀ j < D, bitM J j = 1 → ∃ x < s,
        bitM (seqAt s X j) x = 1 ∧ bitM W x = 1 := by
      intro j hj hJj
      obtain ⟨B', hB', hbad⟩ := ((hJbits j hj).mp hJj).2
      obtain ⟨x, hx, hXx, hlow⟩ := (hrel j B').mp hbad
      have hRx : bitM R x = 1 := (hX.2.1 j hj).2 x hx hXx
      refine ⟨x, hx, hXx, (hWbits x hx).mpr ⟨hRx, ?_⟩⟩
      intro hhigh
      exact hlow (hhigh.of_le_cutoff hB'.le)
    have hJcard : cardMask D J ≤ cardMask s W :=
      disjoint_block_hit_count hI0 s D X J W hX.2.2 hhit
    exact not_lt_of_ge (hJcard.trans hWcard) hJlarge
  push Not at hnotTotal
  obtain ⟨j, hj, hjgood⟩ := hnotTotal
  refine ⟨j, hj, fun x hx hXx ↦ ?_⟩
  have hAx : bitM A x = 1 := hRsub x hx ((hX.2.1 j hj).2 x hx hXx)
  have hall (B : M) : P.HasUnresolvedNeighbours R O B x tstar := by
    by_contra hbad
    exact hjgood B ((hrel j B).mpr ⟨x, hx, hXx, hbad⟩)
  constructor
  · intro B
    exact (hall B).of_le_size hI0 (le_max_left t d₁)
  · apply P.exists_persistent_witnessedStar
    intro B
    obtain ⟨Y₀, hY₀, hYcard, hYgood⟩ := hall B
    have hlargeY : d₁ ≤ cardMask s Y₀ := by
      change d₁ ≤ cardMask P.bound Y₀
      rw [hYcard]
      exact le_max_right t d₁
    have hYsub : ∀ y < s, bitM Y₀ y = 1 → bitM A y = 1 ∧ x ≠ y := by
      intro y hy hYy
      obtain ⟨_hx, _hy, _hRx, hRy, hne, _hO⟩ := (hYgood y hy hYy).1
      exact ⟨hRsub y hy hRy, hne⟩
    have hstar : P.WitnessedSubset x Y₀ k :=
      hWitnessed v s A hA hP x hx hAx Y₀ hY₀ hlargeY hYsub
    exact hstar.hasWitnessedStar hYgood

theorem modelsBlock_of_gphp (hI : ModelsFirstOrderISigma n M)
    (hG : ModelsGPHP (n + 1) M) : ModelsBlock n M :=
  fun ρ hρ ↦ blockSentence_of_gphp hI hG ρ hρ

end Pigeonhole_Principle
