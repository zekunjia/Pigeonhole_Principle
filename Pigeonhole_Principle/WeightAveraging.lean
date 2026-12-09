module

public import Pigeonhole_Principle.InternalSumsWeights
public import Pigeonhole_Principle.WeightAveragingDivision
public import Pigeonhole_Principle.WitnessWeightSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {n : ℕ}

namespace WitnessSystem

set_option maxHeartbeats 1600000 in

theorem Concentrated.averaged {S : WitnessSystem n M} (hconc : S.Concentrated)
    (hI : ModelsFirstOrderISigma n M) (D : M) (hD : 0 < D)
    {f : (Fin 2 → M) → M} (hf : Delta0Function f) (K : M)
    (hfbound : ∀ v, f v < exp2 K)
    (R : InternalSumFamily S.bound (fun v : Fin 2 → M ↦ bitM S.code (v 1) * f v))
    (hpos : ∀ i < D, 0 < R.sum ![i, S.bound])
    (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    ∃ W H : M, S.IsRemaining W H ∧
      ∃ RH : InternalSumFamily S.bound (fun v : Fin 2 → M ↦ bitM H (v 1) * f v),
        ∃ G < exp2 D, ∃ E < exp2 D,
          (∀ i < D, bitM G i = 1 ↔ (k : M) * RH.sum ![i, S.bound] < R.sum ![i, S.bound]) ∧
          (∀ i < D, bitM E i = 1 ↔ R.sum ![i, S.bound] ≤ (k : M) * RH.sum ![i, S.bound]) ∧
          cardMask D G + cardMask D E = D ∧ (t : M) * cardMask D E < D := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let P : M := R.bound + 1
  have hP : 0 < P := lt_of_le_of_lt zero_le (ExpArith.lt_add_one R.bound)
  let q : M → M := fun i ↦ 1 + divM P (R.sum ![i, S.bound])
  have hq : Delta0Function (fun v : Fin 1 → M ↦ q (v 0)) :=
    (Delta0Function.const 1).add
      (Delta0Function.quotient hI0 (.const P) (R.definable.binary_comp (.var 0) (.const S.bound)))
  have hqbound (i : M) : q i ≤ 1 + P := add_le_add le_rfl (divM_le_left hI0 _ _)
  have hnorm (i : M) (hi : i < D) :
      P ≤ q i * R.sum ![i, S.bound] ∧ q i * R.sum ![i, S.bound] ≤ 2 * P :=
    rounded_normalizer_bounds hI0 (hpos i hi)
      (le_trans (R.le_bound _) (ExpArith.lt_add_one _).le)
  let g : (Fin 2 → M) → M := fun v ↦ q (v 0) * f v
  have hg : Delta0Function g := (hq.reindex (fun _ ↦ 0)).mul hf
  let Kg : M := (1 + P) * exp2 K + 1
  have hgbound (v : Fin 2 → M) : g v < exp2 Kg := by
    have hle : g v ≤ (1 + P) * exp2 K :=
      mul_le_mul (hqbound _) (hfbound v).le zero_le zero_le
    exact lt_of_le_of_lt hle (lt_trans (ExpArith.lt_add_one _) (ExpArith.lt_exp2 _))
  have hgswap : Delta0Function (fun v : Fin 2 → M ↦ g ![v 1, v 0]) :=
    hg.binary_comp (.var 1) (.var 0)
  let C : InternalSumFamily D (fun v : Fin 2 → M ↦ g ![v 1, v 0]) :=
    InternalSumFamily.ofBound hI0 hgswap D Kg
      (fun v i _ ↦ by change g ![i, v 0] < exp2 Kg; exact hgbound ![i, v 0])
  let T := InternalSumFamily.masked hI0 hg S.bound S.code Kg hgbound
  let F := T.rowTotals hI0 D
  obtain ⟨μ, hμ⟩ := exists_matrix_weight hI0 S.bound S.code D C
  have hμnorm : F.sum ![D] = μ.norm :=
    matrix_weight_norm hI0 T C μ hμ F.definable_unary F.spec_unary
  have hrow (i : M) : T.sum ![i, S.bound] = q i * R.sum ![i, S.bound] :=
    scaled_row_sum_eq hI0 q R T i
  have hμlow : D * P ≤ μ.norm := by
    rw [← hμnorm]
    exact IsInternalSum.mono hI0 ((Delta0Function.var 0).mul (.const P)) F.definable_unary
      (IsInternalSum.constant D P) F.spec_unary
      (fun i hi ↦ by change P ≤ T.sum ![i, S.bound]; rw [hrow i]; exact (hnorm i hi).1) D le_rfl
  have hμhigh : μ.norm ≤ D * (2 * P) := by
    rw [← hμnorm]
    exact IsInternalSum.mono hI0 F.definable_unary ((Delta0Function.var 0).mul (.const (2 * P)))
      F.spec_unary (IsInternalSum.constant D (2 * P))
      (fun i hi ↦ by change T.sum ![i, S.bound] ≤ 2 * P; rw [hrow i]; exact (hnorm i hi).2) D le_rfl
  have hμpos : 0 < μ.norm := lt_of_lt_of_le (mul_pos hD hP) hμlow
  obtain ⟨W, Ec, hEc, hsmall⟩ := hconc μ hμpos (2 * k * t)
    (Nat.mul_pos (Nat.mul_pos (by decide) hk) ht)
  obtain ⟨H, hH⟩ := S.remaining_exists hI W
  let ν := S.remainingWeight μ hH hEc
  let RH := InternalSumFamily.masked hI0 hf S.bound H K hfbound
  let TH := InternalSumFamily.masked hI0 hg S.bound H Kg hgbound
  let FH := TH.rowTotals hI0 D
  have hν (x : M) (hx : x < S.bound) : ν.value x = C.sum ![x, D] := hμ x hx
  have hνnorm : FH.sum ![D] = cardMask μ.copyBound Ec :=
    matrix_weight_norm hI0 TH C ν hν FH.definable_unary FH.spec_unary
  have hres (i : M) : TH.sum ![i, S.bound] = q i * RH.sum ![i, S.bound] :=
    scaled_row_sum_eq hI0 q RH TH i
  have hn : Delta0Function (fun v : Fin 1 → M ↦ R.sum ![v 0, S.bound]) :=
    R.definable.binary_comp (.var 0) (.const S.bound)
  have hr : Delta0Function (fun v : Fin 1 → M ↦ (k : M) * RH.sum ![v 0, S.bound]) :=
    (Delta0Function.const (k : M)).mul (RH.definable.binary_comp (.var 0) (.const S.bound))
  obtain ⟨E, hE, hes⟩ := (hn.le hr).exists_bitmask hI0 D
  obtain ⟨G, hG, hgs⟩ := (hr.lt hn).exists_bitmask hI0 D
  have hbad (i : M) (hi : i < D) : P * bitM E i ≤ (k : M) * TH.sum ![i, S.bound] := by
    rcases bitM_eq_zero_or_one hI0 E i with hz | ho
    · rw [hz, mul_zero]; exact zero_le
    · rw [ho, mul_one, hres i]
      calc
        P ≤ q i * R.sum ![i, S.bound] := (hnorm i hi).1
        _ ≤ q i * ((k : M) * RH.sum ![i, S.bound]) :=
          mul_le_mul_of_nonneg_left ((hes i hi).mp ho) zero_le
        _ = (k : M) * (q i * RH.sum ![i, S.bound]) := by ac_rfl
  have hbadmass : P * cardMask D E ≤ (k : M) * FH.sum ![D] :=
    IsInternalSum.mono hI0
      (F := fun x ↦ P * cardMask x E) (G := fun x ↦ (k : M) * FH.sum ![x])
      ((Delta0Function.const P).mul (Delta0Function.card hI0 (.var 0) (.const E)))
      ((Delta0Function.const (k : M)).mul FH.definable_unary)
      ((IsInternalSum.card hI0 D E).mul_left P) (FH.spec_unary.mul_left (k : M))
      hbad D le_rfl
  have hprecision : (t : M) * cardMask D E < D := by
    by_contra hnlt
    have hDle : D ≤ (t : M) * cardMask D E := le_of_not_gt hnlt
    have hcontra : μ.norm ≤ ((2 * k * t : ℕ) : M) * cardMask μ.copyBound Ec := by
      calc
        μ.norm ≤ D * (2 * P) := hμhigh
        _ ≤ ((t : M) * cardMask D E) * (2 * P) :=
          mul_le_mul_of_nonneg_right hDle zero_le
        _ = (2 * (t : M)) * (P * cardMask D E) := by ac_rfl
        _ ≤ (2 * (t : M)) * ((k : M) * FH.sum ![D]) :=
          mul_le_mul_of_nonneg_left hbadmass zero_le
        _ = ((2 * k * t : ℕ) : M) * cardMask μ.copyBound Ec := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hνnorm]
          ring
    exact not_lt_of_ge hcontra hsmall
  refine ⟨W, H, hH, RH, G, hG, E, hE, hgs, hes, ?_, hprecision⟩
  obtain ⟨Afull, _, hcard, hfull⟩ := exists_full_mask hI0 D
  refine (cardMask_partition hI0 D Afull G E ?_).trans hcard
  intro i hi
  have hcomp : bitM G i = 1 ↔ ¬ bitM E i = 1 := by
    rw [hgs i hi, hes i hi]
    exact lt_iff_not_ge
  rw [hfull i hi]
  rcases bitM_eq_zero_or_one hI0 G i with hg0 | hg1 <;>
    rcases bitM_eq_zero_or_one hI0 E i with he0 | he1 <;> simp_all

end WitnessSystem

end Pigeonhole_Principle
