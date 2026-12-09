module

public import Pigeonhole_Principle.PartitionPairCoding
public import Pigeonhole_Principle.ComparisonPredicates
public import Pigeonhole_Principle.CertifiedTableExistence

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace ComparisonFormula

variable {M : Type*} [ExpArith M] {p : ℕ}

def TableCutoff (T B x y : M) : Prop :=
  x = y ∨ ¬ ∃ z < B, bitM T (mPair (unorderedPair x y) z) = 1

def TableLambda (T s x y B : M) : Prop :=
  ∃ a < s, TableCutoff T B a x ∧
    ∀ b < s, TableCutoff T B b y → a < b

def TableColorBelow (T s B x y i : M) : Prop :=
  x < y ∧ y < s ∧ ∃ z < B,
    bitM T (mPair (mPair x y) z) = 1 ∧
    (∀ w < z, bitM T (mPair (mPair x y) w) ≠ 1) ∧
    ((i = 0 ∧ TableLambda T s x y (z + 1)) ∨
      (i = 1 ∧ TableLambda T s y x (z + 1)))

def IsPairWitnessTable (ρ : FOFormula (p + 2)) (v : Fin p → M)
    (s B T : M) : Prop :=
  ∀ x < s, ∀ y < s, ∀ z < B,
    bitM T (mPair (unorderedPair x y) z) = 1 ↔
      FOHolds ρ (Fin.snoc (Fin.snoc v (unorderedPair x y)) z)

theorem exists_pairWitnessTable {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi n) (v : Fin p → M) (s B : M) :
    ∃ T : M, IsPairWitnessTable ρ v s B T := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨A, _hA, hAall⟩ := exists_full_mask hI0 (pairIndexBound s)
  obtain ⟨T, hT⟩ := exists_exactWitnessTable hI ρ hρ v (pairIndexBound s) A B
  refine ⟨T, fun x hx y hy z hz ↦ ?_⟩
  have hxy := unorderedPair_lt_bound hI0 hx hy
  exact hT.2 _ hxy (hAall.2 _ hxy) z hz

theorem IsPairWitnessTable.cutoff_iff
    {ρ : FOFormula (p + 2)} {v : Fin p → M} {s B T : M}
    (hT : IsPairWitnessTable ρ v s B T)
    {C x y : M} (hCB : C ≤ B) (hx : x < s) (hy : y < s) :
    TableCutoff T C x y ↔ RawCutoff ρ v C x y := by
  apply or_congr_right
  apply not_congr
  exact exists_congr fun z ↦ and_congr_right fun hz ↦
    hT x hx y hy z (lt_of_lt_of_le hz hCB)

theorem IsPairWitnessTable.lambda_iff
    {ρ : FOFormula (p + 2)} {v : Fin p → M} {s B T : M}
    (hT : IsPairWitnessTable ρ v s B T)
    {C x y : M} (hCB : C ≤ B) (hx : x < s) (hy : y < s) :
    TableLambda T s x y C ↔ RawLambda ρ v s x y C := by
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  apply and_congr (hT.cutoff_iff hCB ha hx)
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  exact imp_congr_left (hT.cutoff_iff hCB hb hy)

theorem IsPairWitnessTable.color_iff
    {ρ : FOFormula (p + 2)} {v : Fin p → M} {s B T : M}
    (hT : IsPairWitnessTable ρ v s B T) (x y i : M) :
    TableColorBelow T s B x y i ↔
      RawColor ρ v s x y i ∧ ¬ RawCutoff ρ v B x y := by
  constructor
  · rintro ⟨hxy, hys, z, hzB, hz, hmin, hi⟩
    have hxs := lt_trans hxy hys
    have ht (w : M) (hw : w < B) :
        bitM T (mPair (mPair x y) w) = 1 ↔
          FOHolds ρ (Fin.snoc (Fin.snoc v (mPair x y)) w) := by
      simpa only [unorderedPair_of_le hxy.le] using hT x hxs y hys w hw
    have hzR := (ht z hzB).mp hz
    have hC : z + 1 ≤ B := add_one_le_iff.mpr hzB
    have hcolor :
        (i = 0 ∧ RawLambda ρ v s x y (z + 1)) ∨
          (i = 1 ∧ RawLambda ρ v s y x (z + 1)) := by
      rcases hi with ⟨hi, h⟩ | ⟨hi, h⟩
      · exact Or.inl ⟨hi, (hT.lambda_iff hC hxs hys).mp h⟩
      · exact Or.inr ⟨hi, (hT.lambda_iff hC hys hxs).mp h⟩
    refine ⟨⟨hxy, hys, z, hzR, fun w hw hR ↦
      hmin w hw ((ht w (lt_trans hw hzB)).mpr hR), hcolor⟩, ?_⟩
    rintro (heq | hn)
    · exact (ne_of_lt hxy) heq
    · apply hn
      exact ⟨z, hzB, by simpa only [min_eq_left hxy.le, max_eq_right hxy.le] using hzR⟩
  · rintro ⟨⟨hxy, hys, z, hzR, hmin, hi⟩, hsep⟩
    have hxs := lt_trans hxy hys
    have hbounded : ∃ w < B, FOHolds ρ (Fin.snoc (Fin.snoc v (mPair x y)) w) := by
      by_contra hn
      apply hsep
      right
      simpa only [min_eq_left hxy.le, max_eq_right hxy.le] using hn
    obtain ⟨w, hwB, hwR⟩ := hbounded
    have hzw : z ≤ w := le_of_not_gt (fun hwz ↦ hmin w hwz hwR)
    have hzB := lt_of_le_of_lt hzw hwB
    have ht (a : M) (ha : a < B) :
        bitM T (mPair (mPair x y) a) = 1 ↔
          FOHolds ρ (Fin.snoc (Fin.snoc v (mPair x y)) a) := by
      simpa only [unorderedPair_of_le hxy.le] using hT x hxs y hys a ha
    have hC : z + 1 ≤ B := add_one_le_iff.mpr hzB
    refine ⟨hxy, hys, z, hzB, (ht z hzB).mpr hzR,
      fun a ha hbit ↦ hmin a ha ((ht a (lt_trans ha hzB)).mp hbit), ?_⟩
    rcases hi with ⟨hi, h⟩ | ⟨hi, h⟩
    · exact Or.inl ⟨hi, (hT.lambda_iff hC hxs hys).mpr h⟩
    · exact Or.inr ⟨hi, (hT.lambda_iff hC hys hxs).mpr h⟩

theorem delta0_tableCutoff (hI0 : ModelsISigma 0 M ∅) (T : M) :
    Delta0Definable (fun w : Fin 3 → M ↦ TableCutoff T (w 0) (w 1) (w 2)) := by
  have hbit : Delta0Definable (fun w : Fin 4 → M ↦
      bitM T (mPair (unorderedPair (w 1) (w 2)) (w 3)) = 1) :=
    (Delta0Function.bit hI0 (.const T)
      (.pair hI0 (.unorderedPair hI0 (.var 1) (.var 2)) (.var 3))).eq (.const 1)
  exact (((Delta0Function.var 1).eq (.var 2)).or
    (hbit.bounded_ex (.var 0)).not).congr (fun _ ↦ Iff.rfl)

theorem delta0_tableLambda (hI0 : ModelsISigma 0 M ∅) (T : M) :
    Delta0Definable (fun w : Fin 4 → M ↦ TableLambda T (w 0) (w 1) (w 2) (w 3)) := by
  have hC := delta0_tableCutoff hI0 T
  have hb : Delta0Definable (fun w : Fin 6 → M ↦
      TableCutoff T (w 3) (w 5) (w 2) → w 4 < w 5) :=
    (hC.reindex ![3, 5, 2]).imp ((Delta0Function.var 4).lt (.var 5))
  have ha : Delta0Definable (fun w : Fin 5 → M ↦
      TableCutoff T (w 3) (w 4) (w 1)) := hC.reindex ![3, 4, 1]
  exact ((ha.and (hb.bounded_all (.var 0))).bounded_ex (.var 0)).congr
    (fun _ ↦ Iff.rfl)

theorem delta0_tableColorBelow (hI0 : ModelsISigma 0 M ∅) (T B : M) :
    Delta0Definable (fun w : Fin 4 → M ↦
      TableColorBelow T (w 0) B (w 1) (w 2) (w 3)) := by
  have hbit : Delta0Definable (fun w : Fin 5 → M ↦
      bitM T (mPair (mPair (w 1) (w 2)) (w 4)) = 1) :=
    (Delta0Function.bit hI0 (.const T)
      (.pair hI0 (.pair hI0 (.var 1) (.var 2)) (.var 4))).eq (.const 1)
  have hprev : Delta0Definable (fun w : Fin 6 → M ↦
      bitM T (mPair (mPair (w 1) (w 2)) (w 5)) ≠ 1) :=
    ((Delta0Function.bit hI0 (.const T)
      (.pair hI0 (.pair hI0 (.var 1) (.var 2)) (.var 5))).eq (.const 1)).not
  have hL := delta0_tableLambda hI0 T
  have hL0 : Delta0Definable (fun w : Fin 5 → M ↦
      TableLambda T (w 0) (w 1) (w 2) (w 4 + 1)) := by
    exact hL.comp ![fun w ↦ w 0, fun w ↦ w 1, fun w ↦ w 2, fun w ↦ w 4 + 1]
      (by intro j; fin_cases j
          · exact .var 0
          · exact .var 1
          · exact .var 2
          · exact (Delta0Function.var 4).add (.const 1))
  have hL1 : Delta0Definable (fun w : Fin 5 → M ↦
      TableLambda T (w 0) (w 2) (w 1) (w 4 + 1)) := by
    exact hL.comp ![fun w ↦ w 0, fun w ↦ w 2, fun w ↦ w 1, fun w ↦ w 4 + 1]
      (by intro j; fin_cases j
          · exact .var 0
          · exact .var 2
          · exact .var 1
          · exact (Delta0Function.var 4).add (.const 1))
  have hc := (((Delta0Function.var 3).eq (.const 0)).and hL0).or
    (((Delta0Function.var 3).eq (.const 1)).and hL1)
  have he := (hbit.and ((hprev.bounded_all (.var 4)).and hc)).bounded_ex (.const B)
  exact (((Delta0Function.var 1).lt (.var 2)).and
    (((Delta0Function.var 2).lt (.var 0)).and he)).congr (fun _ ↦ Iff.rfl)

end ComparisonFormula

end Pigeonhole_Principle
