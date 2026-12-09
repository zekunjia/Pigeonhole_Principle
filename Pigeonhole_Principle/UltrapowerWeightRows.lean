module

public import Pigeonhole_Principle.CodedUltrapowerLos
public import Pigeonhole_Principle.WeightRequirements

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace CodedUltrapower

variable (D : M) (U : Ultrafilter {i : M // i < D}) (hI0 : ModelsISigma 0 M ∅)

theorem validWeightRow_rows_iff (B A : M) (R : RawWeightFamily M) :
    ValidWeightRow (embed D U hI0 B) (embed D U hI0 A)
      (fun j ↦ ofRow D U hI0 (R j).1 (R j).2) ↔
      ∀ᶠ i in (U : Filter {i : M // i < D}), ValidWeightRow B A (R.values i.val) := by
  let φ : FOFormula 6 := validWeightRowFormula (.var 0) (.var 1)
    (.var 2) (.var 3) (.var 4) (.var 5)
  have hφ : φ.IsSigma0 := isSigma0_validWeightRowFormula _ _ _ _ _ _
  let f : Fin 6 → (Fin 1 → M) → M :=
    ![fun _ ↦ B, fun _ ↦ A, fun v ↦ R.entry 0 (v 0), fun v ↦ R.entry 1 (v 0),
      fun v ↦ R.entry 2 (v 0), fun v ↦ R.entry 3 (v 0)]
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    fin_cases j
    · exact .const B
    · exact .const A
    · exact R.delta0_entry hI0 0
    · exact R.delta0_entry hI0 1
    · exact R.delta0_entry hI0 2
    · exact R.delta0_entry hI0 3
  have ht : FOHolds φ (fun j ↦ ofDefinable D U hI0 (hf j)) ↔
      ValidWeightRow (embed D U hI0 B) (embed D U hI0 A)
        (fun j ↦ ofRow D U hI0 (R j).1 (R j).2) := by
    rw [FOHolds, holds_validWeightRowFormula_iff (modelsISigma_zero D U hI0)]
    change ValidWeightRow (embed D U hI0 B) (embed D U hI0 A)
      ![ofRow D U hI0 (R 0).1 (R 0).2, ofRow D U hI0 (R 1).1 (R 1).2,
        ofRow D U hI0 (R 2).1 (R 2).2, ofRow D U hI0 (R 3).1 (R 3).2] ↔ _
    have heq :
        ![ofRow D U hI0 (R 0).1 (R 0).2, ofRow D U hI0 (R 1).1 (R 1).2,
          ofRow D U hI0 (R 2).1 (R 2).2, ofRow D U hI0 (R 3).1 (R 3).2] =
          (fun j ↦ ofRow D U hI0 (R j).1 (R j).2) := by
      ext j
      fin_cases j <;> rfl
    rw [heq]
  have hs (i : {i : M // i < D}) :
      FOHolds φ (fun j ↦ f j ![i.val]) ↔ ValidWeightRow B A (R.values i.val) := by
    rw [FOHolds, holds_validWeightRowFormula_iff hI0]
    change ValidWeightRow B A ![R.entry 0 i.val, R.entry 1 i.val,
      R.entry 2 i.val, R.entry 3 i.val] ↔ _
    have heq : ![R.entry 0 i.val, R.entry 1 i.val, R.entry 2 i.val, R.entry 3 i.val] =
        R.values i.val := by
      ext j
      fin_cases j <;> rfl
    rw [heq]
  exact ht.symm.trans ((hasLos_delta0 D U hI0 hφ f hf).trans
    (Filter.eventually_congr (Filter.Eventually.of_forall hs)))

theorem exists_valid_weight_representatives (B A : M)
    (q : Fin 4 → Carrier D U hI0)
    (hq : ValidWeightRow (embed D U hI0 B) (embed D U hI0 A) q) :
    ∃ R : RawWeightFamily M, R.Valid B A D ∧
      ∀ j, ofRow D U hI0 (R j).1 (R j).2 = q j := by
  classical
  choose R hR using fun j ↦ ofRow_surjective D U hI0 (q j)
  let R' : RawWeightFamily M := R
  have hv : (fun j ↦ ofRow D U hI0 (R' j).1 (R' j).2) = q := funext hR
  have hvalid : ∀ᶠ i in (U : Filter {i : M // i < D}),
      ValidWeightRow B A (R'.values i.val) :=
    (validWeightRow_rows_iff D U hI0 B A R').mp (hv.symm ▸ hq)
  obtain ⟨i, hi⟩ := hvalid.exists
  obtain ⟨T, hT, hpatch⟩ := R'.exists_patch hI0 B A D (R'.values i.val) hi
  refine ⟨T, hT, fun j ↦ ?_⟩
  apply Eq.trans _ (hR j)
  apply Subtype.ext
  apply (ArithGerm.ofFunction_eq_iff U).mpr
  exact hvalid.mono fun i hi ↦ congrFun (hpatch i.val i.property hi) j

theorem codedRowSum_rows_iff (B H : M) (R : RawWeightFamily M) (J Kout cout : M) :
    CodedRowSum (embed D U hI0 B) (embed D U hI0 H)
      (ofRow D U hI0 (R 0).1 (R 0).2) (ofRow D U hI0 (R 1).1 (R 1).2)
      (embed D U hI0 J) (ofRow D U hI0 Kout cout) ↔
    ∀ᶠ i in (U : Filter {i : M // i < D}),
      CodedRowSum B H (R.entry 0 i.val) (R.entry 1 i.val) J (seqAt Kout cout i.val) := by
  let φ : FOFormula 6 := codedRowSumFormula (.var 0) (.var 1)
    (.var 2) (.var 3) (.var 4) (.var 5)
  have hφ : φ.IsSigma0 := isSigma0_codedRowSumFormula _ _ _ _ _ _
  let f : Fin 6 → (Fin 1 → M) → M :=
    ![fun _ ↦ B, fun _ ↦ H, fun v ↦ R.entry 0 (v 0), fun v ↦ R.entry 1 (v 0),
      fun _ ↦ J, fun v ↦ seqAt Kout cout (v 0)]
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    fin_cases j
    · exact .const B
    · exact .const H
    · exact R.delta0_entry hI0 0
    · exact R.delta0_entry hI0 1
    · exact .const J
    · exact Delta0Function.seq hI0 (.const Kout) (.const cout) (.var 0)
  have ht : FOHolds φ (fun j ↦ ofDefinable D U hI0 (hf j)) ↔
      CodedRowSum (embed D U hI0 B) (embed D U hI0 H)
        (ofRow D U hI0 (R 0).1 (R 0).2) (ofRow D U hI0 (R 1).1 (R 1).2)
        (embed D U hI0 J) (ofRow D U hI0 Kout cout) := by
    rw [FOHolds, holds_codedRowSumFormula_iff (modelsISigma_zero D U hI0)]
    rfl
  have hs (i : {i : M // i < D}) :
      FOHolds φ (fun j ↦ f j ![i.val]) ↔
        CodedRowSum B H (R.entry 0 i.val) (R.entry 1 i.val) J (seqAt Kout cout i.val) := by
    rw [FOHolds, holds_codedRowSumFormula_iff hI0]
    rfl
  exact ht.symm.trans ((hasLos_delta0 D U hI0 hφ f hf).trans
    (Filter.eventually_congr (Filter.Eventually.of_forall hs)))

theorem scaled_sum_rows_iff (B : M) (R : RawWeightFamily M) (k : ℕ) (J Kout cout : M) :
    (k : Carrier D U hI0) * seqAt (embed D U hI0 J) (ofRow D U hI0 Kout cout)
      (embed D U hI0 B) <
      seqAt (ofRow D U hI0 (R 2).1 (R 2).2) (ofRow D U hI0 (R 3).1 (R 3).2)
        (embed D U hI0 B) ↔
    ∀ᶠ i in (U : Filter {i : M // i < D}),
      (k : M) * seqAt J (seqAt Kout cout i.val) B <
        seqAt (R.entry 2 i.val) (R.entry 3 i.val) B := by
  let φ : FOFormula 5 := seqScaledLtFormula (.natLit k) (.var 1) (.var 2)
    (.var 0) (.var 3) (.var 4)
  have hφ : φ.IsSigma0 := isSigma0_seqScaledLtFormula _ _ _ _ _ _
  let f : Fin 5 → (Fin 1 → M) → M :=
    ![fun _ ↦ B, fun _ ↦ J, fun v ↦ seqAt Kout cout (v 0),
      fun v ↦ R.entry 2 (v 0), fun v ↦ R.entry 3 (v 0)]
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    fin_cases j
    · exact .const B
    · exact .const J
    · exact Delta0Function.seq hI0 (.const Kout) (.const cout) (.var 0)
    · exact R.delta0_entry hI0 2
    · exact R.delta0_entry hI0 3
  have ht : FOHolds φ (fun j ↦ ofDefinable D U hI0 (hf j)) ↔
      (k : Carrier D U hI0) * seqAt (embed D U hI0 J) (ofRow D U hI0 Kout cout)
        (embed D U hI0 B) <
        seqAt (ofRow D U hI0 (R 2).1 (R 2).2) (ofRow D U hI0 (R 3).1 (R 3).2)
          (embed D U hI0 B) := by
    rw [FOHolds, holds_seqScaledLtFormula_iff (modelsISigma_zero D U hI0)]
    simp only [L2Term.eval_natLit]
    rfl
  have hs (i : {i : M // i < D}) : FOHolds φ (fun j ↦ f j ![i.val]) ↔
      (k : M) * seqAt J (seqAt Kout cout i.val) B <
        seqAt (R.entry 2 i.val) (R.entry 3 i.val) B := by
    rw [FOHolds, holds_seqScaledLtFormula_iff hI0]
    simp only [L2Term.eval_natLit]
    rfl
  exact ht.symm.trans ((hasLos_delta0 D U hI0 hφ f hf).trans
    (Filter.eventually_congr (Filter.Eventually.of_forall hs)))

end CodedUltrapower

end Pigeonhole_Principle
