module

public import Pigeonhole_Principle.ADRTreeTests
public import Pigeonhole_Principle.OracleDefinablePrograms
public import Pigeonhole_Principle.BinaryCylinderLifts
public import Pigeonhole_Principle.CodedMaskDifferences

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.ADR

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness

universe u
variable {M : Type u} [ExpArith M]

/-- The slack in an ADR measure bound at index `i + 1`, with epsilon
`1 / 2^(i + 1)`, gives the cover estimate needed at tree-test index `i`. -/
theorem shifted_measure_cover {i l D : M}
    (h : exp2 (i + 1) * (exp2 (i + 1) * exp2 l) <
      exp2 (i + 1) * (exp2 (i + 1) * cardMask (exp2 l) D + exp2 l) +
        1 * exp2 (i + 1) * exp2 l) :
    exp2 i * exp2 l < exp2 i * cardMask (exp2 l) D + exp2 l := by
  have hcancel : exp2 (i + 1) * exp2 l <
      exp2 (i + 1) * cardMask (exp2 l) D + 2 * exp2 l := by
    apply (mul_lt_mul_iff_right₀ (exp2_pos (i + 1))).mp
    calc
      exp2 (i + 1) * (exp2 (i + 1) * exp2 l) <
          exp2 (i + 1) * (exp2 (i + 1) * cardMask (exp2 l) D + exp2 l) +
            1 * exp2 (i + 1) * exp2 l := h
      _ = exp2 (i + 1) *
          (exp2 (i + 1) * cardMask (exp2 l) D + 2 * exp2 l) := by ring
  apply (mul_lt_mul_iff_right₀ (show (0 : M) < 2 from zero_lt_two)).mp
  calc
    2 * (exp2 i * exp2 l) = exp2 (i + 1) * exp2 l := by
      rw [exp2_succ_eq_two_mul]
      ring
    _ < exp2 (i + 1) * cardMask (exp2 l) D + 2 * exp2 l := hcancel
    _ = 2 * (exp2 i * cardMask (exp2 l) D + exp2 l) := by
      rw [exp2_succ_eq_two_mul]
      ring

/-- A level disjoint from the cylinders of a sufficiently large finite cover
has the required tree-test density. This counting argument uses only bounded
induction; the finite synchronization of the cover is handled separately. -/
theorem small_level_of_avoids_cover (h0 : ModelsISigma 0 M ∅)
    {i l L D A : M} (hl : l ≤ L)
    (hcover : exp2 i * exp2 l ≤ exp2 i * cardMask (exp2 l) D + exp2 l)
    (havoid : ∀ u < exp2 L, bitM A u = 1 →
      ∀ x < exp2 l, bitM D x = 1 → ¬ Prefix (mk l x) (mk L u)) :
    exp2 i * cardMask (exp2 L) A ≤ exp2 L := by
  obtain ⟨F, _hF, hcardF, hfull⟩ := exists_full_mask h0 (exp2 l)
  obtain ⟨C, hC⟩ := exists_maskDifference h0 (exp2 l) F D
  have hpart : cardMask (exp2 l) D + cardMask (exp2 l) C = exp2 l :=
    (hC.card h0 (fun x hx _ ↦ hfull x hx)).trans hcardF
  have hsmall : exp2 i * cardMask (exp2 l) C ≤ exp2 l := by
    apply (add_le_add_iff_left (exp2 i * cardMask (exp2 l) D)).mp
    calc
      exp2 i * cardMask (exp2 l) D + exp2 i * cardMask (exp2 l) C =
          exp2 i * exp2 l := by rw [← mul_add, hpart]
      _ ≤ exp2 i * cardMask (exp2 l) D + exp2 l := hcover
  obtain ⟨B, hB⟩ := exists_levelLiftMask h0 l C L
  have hsub : MaskSubset (exp2 L) A B := by
    intro u hu hAu
    let σ := restrict (mk L u) l
    have hp : Prefix σ (mk L u) := restrict_prefix h0 (valid_mk h0 hu)
      (by simpa only [length_mk h0] using hl)
    have hv : value σ < exp2 l := by
      simpa only [σ, Valid, length_restrict h0] using hp.1
    have hσ : mk l (value σ) = σ := by
      simpa only [σ, length_restrict h0] using mk_length_value h0 σ
    have hnot : bitM D (value σ) ≠ 1 := fun hDx ↦
      havoid u hu hAu (value σ) hv hDx (hσ.symm ▸ hp)
    exact (hB.2 u hu).mpr
      ⟨value σ, hv, (hC.2 _ hv).mpr ⟨hfull _ hv, hnot⟩, hσ.symm ▸ hp⟩
  have hcard : cardMask (exp2 L) A ≤ cardMask (exp2 L) B := hsub.card_le h0
  apply (mul_le_mul_iff_right₀ (exp2_pos l)).mp
  calc
    exp2 l * (exp2 i * cardMask (exp2 L) A) =
        exp2 i * (exp2 l * cardMask (exp2 L) A) := by ring
    _ ≤ exp2 i * (exp2 l * cardMask (exp2 L) B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard zero_le) zero_le
    _ = exp2 i * (exp2 L * cardMask (exp2 l) C) := by
      rw [levelLift_scaled_card h0 hl hB]
    _ = exp2 L * (exp2 i * cardMask (exp2 l) C) := by ring
    _ ≤ exp2 L * exp2 l := mul_le_mul_of_nonneg_left hsmall zero_le
    _ = exp2 l * exp2 L := mul_comm _ _

/-- A strict ADR presentation gives a tree array satisfying the finite-union
measure bound after shifting its component index once. -/
theorem approxTree_arrayBounds {Z : Set M} (hi : ModelsOracleISigma 1 M Z)
    (P : Presentation Z) {p q : M}
    (hp : ∀ i d j, OracleProgram.Computes Z p (OracleProgram.packInputs ![i, d, j])
      (OracleProgram.truthValue (P.enabled i d j)))
    (hq : ∀ i d j, OracleProgram.Computes Z q (OracleProgram.packInputs ![i, d, j])
      (P.label i d j)) (hstrict : P.Strict) (hmeasure : P.Measure) :
    ArrayBounds (ApproxTree p q Z) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  refine ⟨approxTree_isTree p q Z, ?_⟩
  intro i d
  obtain ⟨l, D, N, _hD, hcover, hdensity⟩ :=
    hmeasure (i + 1) d 1 (exp2 (i + 1)) zero_lt_one (exp2_pos (i + 1))
  have hfinite : ∀ x < exp2 l, bitM D x = 1 →
      ∃ j, P.enabled (i + 1) d j ∧ Prefix (P.label (i + 1) d j) (mk l x) := by
    intro x hx hDx
    obtain ⟨j, _hj, hen, hpre⟩ := hcover x hx hDx
    exact ⟨j, hen, hpre⟩
  obtain ⟨Q, hQ⟩ := finite_refutation_bound hi P hp hq hstrict i d l D hfinite
  let L := l + Q + 1
  have hl : l ≤ L := le_trans le_self_add le_self_add
  have hQL : Q ≤ L := le_trans le_add_self le_self_add
  have hpred : OracleDelta0Definable Z
      (fun v : Fin 2 → M ↦ ApproxTree p q Z i (v 1) (mk L (v 0))) :=
    ((approxTree_definable h0 p q Z).comp
      ![fun _ : Fin 2 → M ↦ i, fun v ↦ v 1, fun v ↦ mk L (v 0)]
      (by intro j; fin_cases j
          · exact .const i
          · exact .var 1
          · exact .pair h0 (.const L) (.var 0))).congr (fun _ ↦ Iff.rfl)
  obtain ⟨A, hA⟩ := (hpred.bounded_ex (.const (d + 1))).exists_bitmask
    (ModelsOracleISigma.zero hi) (exp2 L)
  have hlevel : IsUnionLevelMask (ApproxTree p q Z) i d L A := hA
  refine ⟨L, A, hlevel, ?_⟩
  apply small_level_of_avoids_cover h0 hl (shifted_measure_cover hdensity).le
  intro u hu hAu x hx hDx hpre
  obtain ⟨j, hj, htree⟩ := (hlevel.2 u hu).mp hAu
  obtain ⟨w, hw, hrun, hwpre⟩ := hQ j hj x hx hDx
  exact htree.2 w (by
    rw [length_mk h0]
    exact lt_of_lt_of_le hw hQL) ⟨hrun, hwpre.trans hpre⟩

/-- The computable tree test obtained from a strict ADR presentation captures
exactly its components with positive indices. -/
theorem Presentation.exists_shifted_treeTest {Z : Set M}
    (P : Presentation Z) (hi : ModelsOracleISigma 1 M Z)
    (hstrict : P.Strict) (hmeasure : P.Measure) :
    ∃ e : M, TreeTest e Z ∧ ∀ (Y : Set M), Amenable Y → ∀ i : M,
      (∃ j, IsPath (ProgramTree e Z i j) Y) ↔ P.Component (i + 1) Y := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  obtain ⟨p, hp⟩ := P.flagProgram
  obtain ⟨q, hq⟩ := P.labelProgram
  obtain ⟨e, htest, heq⟩ := (approxTree_arrayBounds hi P hp hq hstrict hmeasure).exists_program
    (approxTree_definable h0 p q Z) hi
  refine ⟨e, htest, fun Y hY i ↦ ?_⟩
  apply Iff.trans (exists_congr fun j ↦ BinaryTree.isPath_congr (heq i j) Y)
  exact approxTree_components h0 P hp hq hY i

theorem source_implies_random {S : Set (Set M)} (rca : ModelsRCA0 M S) {Y Z : Set M}
    (hY : Y ∈ S) (hZ : Z ∈ S) (h : SourceRandom Y Z) : Random Y Z := by
  intro P hstrict hmeasure
  obtain ⟨e, htest, hcomponents⟩ := P.exists_shifted_treeTest
    (oracleISigma_of_rca0 rca hZ) hstrict hmeasure
  obtain ⟨i, havoid⟩ := h e htest
  refine ⟨i + 1, fun hcaptured ↦ ?_⟩
  obtain ⟨j, hpath⟩ := (hcomponents Y (amenable_of_rca0 rca hY) i).mpr hcaptured
  exact havoid j hpath

theorem random_iff_source {S : Set (Set M)} (rca : ModelsRCA0 M S) {Y Z : Set M}
    (hY : Y ∈ S) (hZ : Z ∈ S) : Random Y Z ↔ SourceRandom Y Z :=
  ⟨random_implies_source rca hY hZ, source_implies_random rca hY hZ⟩

end Pigeonhole_Principle.HalfMeasureTrees.ADR
