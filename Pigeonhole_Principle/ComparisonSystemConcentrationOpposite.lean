module

public import Pigeonhole_Principle.ComparisonSystemConcentration
public import Pigeonhole_Principle.ComparisonSystemConcentrationRows
public import Pigeonhole_Principle.ComparisonSystemAdjacentOpposite

@[expose] public section

namespace Pigeonhole_Principle.PartitionSystem

open ExpArith ComparisonFormula ComparisonConcentration

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

set_option maxHeartbeats 1600000 in
theorem comparisonPresentation_opposite_half (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (A : M) (hA : A < exp2 P.size) (hI0 : ModelsISigma 0 M ∅) :
    ((P.comparisonPresentation A hA).oppositeSystem hI0 (2 * b + 1)).HalfConcentrated := by
  have hT : P.Total := hconc.halfConcentrated.total hI0
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  let C := P.comparisonPresentation A hA
  let T := C.oppositeSystem hI0 (2 * b + 1)
  intro μ hpos
  obtain ⟨c, _hc, hentry, _hinc⟩ :=
    exists_coded_enumeration hI0 μ.copyBound μ.copies μ.norm le_rfl
  let owner : M → M := fun i ↦ mUnpair1 (seqAt μ.copyBound c i)
  let subset : M → M := fun i ↦ mUnpair1 (owner i)
  have howner (i : M) (hi : i < μ.norm) : T.Mem (owner i) :=
    μ.mem_owner (hentry i hi).1 (hentry i hi).2.1
  have hsubcard (i : M) (hi : i < μ.norm) :
      cardMask P.size (subset i) = 2 * b + 1 := by
    obtain ⟨H, j, _hj, hH, heq⟩ := (C.oppositeSystem_mem hI0 (2 * b + 1) _).mp (howner i hi)
    change cardMask P.size (mUnpair1 (owner i)) = _
    rw [← heq, mUnpair1_mPair hI0]
    exact hH.2.1
  have hcolor (i : M) (hi : i < μ.norm) : mUnpair2 (owner i) < 2 := by
    obtain ⟨H, j, hj, _hH, heq⟩ := (C.oppositeSystem_mem hI0 (2 * b + 1) _).mp (howner i hi)
    rw [← heq, mUnpair2_mPair hI0]
    exact hj
  have hsubdef : Delta0Function (fun v : Fin 2 → M ↦ subset (v 0)) :=
    .unpairLeft hI0 (.unpairLeft hI0 (.seq hI0 (.const μ.copyBound) (.const c) (.var 0)))
  have hadj : Delta0Definable (fun v : Fin 2 → M ↦
      ComparisonAdjacent.Adj P.size (subset (v 0)) (v 1)) :=
    (ComparisonAdjacent.delta0_adj hI0 P.size).comp
      ![fun v : Fin 2 → M ↦ subset (v 0), fun v ↦ v 1]
      (by intro j; fin_cases j; exact hsubdef; exact .var 1)
  obtain ⟨J₀, hJ₀, _hJb, hJ₀s⟩ := hadj.exists_bitmask_function hI0 P.system.bound
  let J : M → M := fun i ↦ J₀ ![i]
  have hJdef : Delta0Function (fun v : Fin 1 → M ↦ J (v 0)) := by
    refine hJ₀.congr fun v ↦ congrArg J₀ ?_
    ext j
    fin_cases j
    rfl
  have hJs (i p : M) (hp : p < P.system.bound) :
      bitM (J i) p = 1 ↔ ComparisonAdjacent.Adj P.size (subset i) p := hJ₀s ![i] p hp
  have hJmem (i p : M) (hp : p < P.system.bound) (hbit : bitM (J i) p = 1) :
      P.system.Mem p := by
    have ha := (hJs i p hp).mp hbit
    exact (P.domain_iff p).mpr
      ⟨mUnpair1 p, mUnpair2 p, ha.1, ha.2.1, mPair_mUnpair hI0 p⟩
  let f : (Fin 2 → M) → M := fun v ↦ bitM (J (v 0)) (v 1)
  have hf : Delta0Function f :=
    .bit hI0 (hJdef.comp ![fun v : Fin 2 → M ↦ v 0]
      (by intro j; fin_cases j; exact .var 0)) (.var 1)
  have hfbound (v : Fin 2 → M) : f v < exp2 (1 : M) :=
    lt_of_le_of_lt (bitM_le_one hI0 _ _) (lt_exp2 1)
  let Rows := InternalSumFamily.masked hI0 hf P.system.bound P.system.code 1 hfbound
  have hrow (i : M) (hi : i < μ.norm) : Rows.sum ![i, P.system.bound] = 2 * b := by
    have hmass := masked_bit_sum hI0 P.system.bound P.system.code J Rows i (J i)
      (fun p hp ↦ ⟨fun hbit ↦ ⟨(hJmem i p hp hbit).2, hbit⟩, And.right⟩)
    rw [hmass]
    exact ComparisonAdjacent.adjacent_mask_card_at hI0 P.size (subset i) (2 * b)
      P.system.bound (J i) (hsubcard i hi)
      (fun x y hxy hy ↦ ((P.domain_iff _).mpr ⟨x, y, hxy, hy, rfl⟩).1) (hJs i)
  obtain ⟨B, Rem, hRem, Res, G, _hG, Bad, _hBad, _hGs, hBs, _hpart, hsmall⟩ :=
    hconc.averaged hI μ.norm hpos hf 1 hfbound Rows
      (fun i hi ↦ by rw [hrow i hi]; exact mul_pos ExpArith.two_pos hbpos)
      2 2 (by decide) (by decide)
  obtain ⟨w, hw⟩ := P.comparisonPresentation_common hI A hA B
  let V := mPair P.size (mPair P.size w) + 1
  have hgood (i : M) (hi : i < μ.norm)
      (hgoodrow : 2 * Res.sum ![i, P.system.bound] < Rows.sum ![i, P.system.bound]) :
      ∃ z < V, T.Rel (owner i) z := by
    have hpred : Delta0Definable (fun v : Fin 1 → M ↦
        bitM Rem (v 0) = 1 ∧ bitM (J i) (v 0) = 1) :=
      ((Delta0Function.bit hI0 (.const Rem) (.var 0)).eq (.const 1)).and
        ((Delta0Function.bit hI0 (.const (J i)) (.var 0)).eq (.const 1))
    obtain ⟨E, _hE, hEs⟩ := hpred.exists_bitmask hI0 P.system.bound
    have hEadj (p : M) (hp : p < P.system.bound) : bitM E p = 1 ↔
        bitM Rem p = 1 ∧ ComparisonAdjacent.Adj P.size (subset i) p :=
      (hEs p hp).trans (and_congr_right fun _ ↦ hJs i p hp)
    have hmass : Res.sum ![i, P.system.bound] = cardMask P.system.bound E :=
      masked_bit_sum hI0 P.system.bound Rem J Res i E hEs
    have hEsmall : cardMask P.system.bound E < b := by
      rw [hmass, hrow i hi] at hgoodrow
      by_contra hn
      exact not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hn) zero_le) hgoodrow
    obtain ⟨u, v, huv, hv, hHu, hHv, hsep, hcolorOpp⟩ :=
      P.exists_opposite_resolved_adjacent hI hT b B (subset i) Rem E
        (mUnpair2 (owner i)) hwidth (hsubcard i hi) hRem hEadj hEsmall (hcolor i hi)
    have hmat := hw u v (otherColor (mUnpair2 (owner i)))
      ((P.comparisonPresentation_rel_iff hI A hA _ _ _).mpr hcolorOpp) hsep
    have hzV : mPair u (mPair v w) < V := by
      apply lt_of_le_of_lt _ (ExpArith.lt_add_one _)
      exact le_trans (mPair_mono_left hI0 (lt_trans huv hv).le)
        (mPair_mono_right hI0 (mPair_mono_left hI0 hv.le))
    refine ⟨mPair u (mPair v w), hzV, (C.oppositeSystem_rel hI0 (2 * b + 1) _ _).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      (show mUnpair2 (owner i) < 2 ∧ u < v ∧ bitM (subset i) u = 1 ∧
        bitM (subset i) v = 1 ∧ FOHolds C.formula
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc C.values u) v)
            (otherColor (mUnpair2 (owner i)))) w) from
        ⟨hcolor i hi, huv, hHu, hHv, hmat⟩)
  obtain ⟨H, hH⟩ := T.remaining_exists hI V
  obtain ⟨E, hE⟩ := T.weightedRemaining_of_remaining hI0 μ hH
  have hcard : cardMask μ.copyBound E ≤ cardMask μ.norm Bad := by
    apply cardMask_le_of_definable_injection hI0 μ.copyBound E μ.norm Bad
      (fun p ↦ cardMask p μ.copies) (.card hI0 (.var 0) (.const μ.copies))
    · intro p hp hbit
      exact cardMask_lt_of_bit hI0 hp ((hE.2 p hp).mp hbit).1
    · intro p hp hbit
      obtain ⟨hcopy, hnone⟩ := (hE.2 p hp).mp hbit
      have hr : cardMask p μ.copies < μ.norm := cardMask_lt_of_bit hI0 hp hcopy
      apply (hBs _ hr).mpr
      by_contra hn
      obtain ⟨z, hz, htz⟩ := hgood _ hr (lt_of_not_ge hn)
      have hlookup := enumeration_at_rank hI0 μ.copyBound μ.copies c hentry p hp hcopy
      have hown : owner (cardMask p μ.copies) = mUnpair1 p := by
        change mUnpair1 (seqAt μ.copyBound c (cardMask p μ.copies)) = _
        rw [hlookup]
      exact hnone ⟨z, hz, hown ▸ htz⟩
    · intro p hp hbit q hq hqbit heq
      exact rank_injective_on_mask hI0 μ.copies ((hE.2 p hp).mp hbit).1
        ((hE.2 q hq).mp hqbit).1 heq
  refine ⟨V, E, hE, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcard zero_le) hsmall

theorem comparisonPresentation_opposite_concentrated (P : PartitionSystem (n + 1) M)
    (hI : ModelsFirstOrderISigma (n + 1) M) (hconc : P.system.Concentrated)
    {b : M} (hb : 1 ≤ b) (hwidth : P.WidthAtMost (b + 1))
    (A : M) (hA : A < exp2 P.size) (hI0 : ModelsISigma 0 M ∅) :
    ((P.comparisonPresentation A hA).oppositeSystem hI0 (2 * b + 1)).Concentrated :=
  (P.comparisonPresentation_opposite_half hI hconc hb hwidth A hA hI0).concentrated hI0

end Pigeonhole_Principle.PartitionSystem
