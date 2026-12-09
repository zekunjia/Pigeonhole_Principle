module

public import Pigeonhole_Principle.DefinablePiecewise
public import Pigeonhole_Principle.TableArithmeticFormulas
public import Pigeonhole_Principle.CodedUltrapowerRows
public import Pigeonhole_Principle.PointWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def ValidWeightRow (B A : M) (q : Fin 4 → M) : Prop :=
  q 1 < exp2 (q 0 * B) ∧ CodedRowSum B A (q 0) (q 1) (q 2) (q 3) ∧
    0 < seqAt (q 2) (q 3) B

def validWeightRowFormula {m k : ℕ} (tB tA tK tc tL td : L2Term m) : L2Formula m k :=
  .and (.lt tc (.exp2 (.mul tK tB)))
    (.and (codedRowSumFormula tB tA tK tc tL td) (seqPositiveFormula tL td tB))

theorem isSigma0_validWeightRowFormula {m k : ℕ} (tB tA tK tc tL td : L2Term m) :
    (validWeightRowFormula (k := k) tB tA tK tc tL td).IsSigma0 :=
  .and (.lt _ _) (.and (isSigma0_codedRowSumFormula _ _ _ _ _ _)
    (isSigma0_seqPositiveFormula _ _ _))

theorem holds_validWeightRowFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tB tA tK tc tL td : L2Term m) :
    (validWeightRowFormula tB tA tK tc tL td).Holds v S ↔
      ValidWeightRow (tB.eval v) (tA.eval v) ![tK.eval v, tc.eval v, tL.eval v, td.eval v] := by
  simp only [validWeightRowFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Term.eval_exp2, L2Term.eval_mul, holds_codedRowSumFormula_iff hI0,
    holds_seqPositiveFormula_iff hI0, ValidWeightRow, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  rfl

theorem delta0_validWeightRow (hI0 : ModelsISigma 0 M ∅) (B A : M) :
    Delta0Definable (fun q : Fin 4 → M ↦ ValidWeightRow B A q) := by
  let φ : FOFormula (2 + 4) := validWeightRowFormula (.var 0) (.var 1)
    (.var 2) (.var 3) (.var 4) (.var 5)
  have hφ : φ.IsSigma0 := isSigma0_validWeightRowFormula _ _ _ _ _ _
  refine (Delta0Definable.of_formula_params (m := 2) φ hφ ![B, A]).congr fun q ↦ ?_
  rw [holds_validWeightRowFormula_iff hI0]
  have hq : ![q 0, q 1, q 2, q 3] = q := by ext i; fin_cases i <;> rfl
  change ValidWeightRow B A ![q 0, q 1, q 2, q 3] ↔ ValidWeightRow B A q
  rw [hq]

theorem exists_validWeightRow (hI0 : ModelsISigma 0 M ∅) {B A x : M}
    (hx : x < B) (hmem : bitM A x = 1) :
    ∃ q : Fin 4 → M, ValidWeightRow B A q := by
  obtain ⟨μ, _, hnorm⟩ := CodedWeight.exists_point hI0 B A x hx hmem
  obtain ⟨L, d, hd, hsum⟩ := μ.exists_sum_trace hI0
  refine ⟨![μ.width, μ.row, L, d], μ.row_lt, hd, ?_⟩
  change 0 < seqAt L d B
  rw [hsum, hnorm]
  exact zero_lt_one

abbrev RawWeightFamily (M : Type*) := Fin 4 → M × M

namespace RawWeightFamily

noncomputable def entry (R : RawWeightFamily M) (j : Fin 4) (i : M) : M :=
  seqAt (R j).1 (R j).2 i

noncomputable def values (R : RawWeightFamily M) (i : M) : Fin 4 → M :=
  fun j ↦ R.entry j i

def Valid (R : RawWeightFamily M) (B A D : M) : Prop :=
  ∀ i < D, ValidWeightRow B A (R.values i)

theorem delta0_entry (hI0 : ModelsISigma 0 M ∅) (R : RawWeightFamily M) (j : Fin 4) :
    Delta0Function (fun v : Fin 1 → M ↦ R.entry j (v 0)) :=
  Delta0Function.seq hI0 (.const (R j).1) (.const (R j).2) (.var 0)

theorem delta0_valid (hI0 : ModelsISigma 0 M ∅) (R : RawWeightFamily M) (B A : M) :
    Delta0Definable (fun v : Fin 1 → M ↦ ValidWeightRow B A (R.values (v 0))) :=
  (delta0_validWeightRow hI0 B A).comp
    (fun j v ↦ R.entry j (v 0)) (fun j ↦ R.delta0_entry hI0 j)

theorem delta0_value (hI0 : ModelsISigma 0 M ∅) (R : RawWeightFamily M) :
    Delta0Function (fun v : Fin 2 → M ↦ seqAt (R.entry 0 (v 0)) (R.entry 1 (v 0)) (v 1)) :=
  Delta0Function.seq hI0
    (Delta0Function.seq hI0 (.const (R 0).1) (.const (R 0).2) (.var 0))
    (Delta0Function.seq hI0 (.const (R 1).1) (.const (R 1).2) (.var 0)) (.var 1)

theorem delta0_sum (hI0 : ModelsISigma 0 M ∅) (R : RawWeightFamily M) :
    Delta0Function (fun v : Fin 2 → M ↦ seqAt (R.entry 2 (v 0)) (R.entry 3 (v 0)) (v 1)) :=
  Delta0Function.seq hI0
    (Delta0Function.seq hI0 (.const (R 2).1) (.const (R 2).2) (.var 0))
    (Delta0Function.seq hI0 (.const (R 3).1) (.const (R 3).2) (.var 0)) (.var 1)

theorem value_lt (hI0 : ModelsISigma 0 M ∅) (R : RawWeightFamily M) (i x : M) :
    seqAt (R.entry 0 i) (R.entry 1 i) x < exp2 (exp2 (R 0).1) :=
  lt_of_lt_of_le (seqAt_lt hI0 _ _ _) (exp2_mono (seqAt_lt hI0 _ _ _).le)

theorem sum_lt (hI0 : ModelsISigma 0 M ∅) (R : RawWeightFamily M) (i x : M) :
    seqAt (R.entry 2 i) (R.entry 3 i) x < exp2 (exp2 (R 2).1) :=
  lt_of_lt_of_le (seqAt_lt hI0 _ _ _) (exp2_mono (seqAt_lt hI0 _ _ _).le)

theorem exists_patch (hI0 : ModelsISigma 0 M ∅) (R : RawWeightFamily M)
    (B A D : M) (q : Fin 4 → M) (hq : ValidWeightRow B A q) :
    ∃ T : RawWeightFamily M, T.Valid B A D ∧
      ∀ i < D, ValidWeightRow B A (R.values i) → T.values i = R.values i := by
  classical
  let f : Fin 4 → (Fin 1 → M) → M := fun j v ↦
    if ValidWeightRow B A (R.values (v 0)) then R.entry j (v 0) else q j
  have hf (j : Fin 4) : Delta0Function (f j) :=
    Delta0Function.ite (R.delta0_valid hI0 B A) (R.delta0_entry hI0 j) (.const (q j))
  choose K c _hc hs using fun j ↦ (hf j).exists_interval_code hI0 D
  let T : RawWeightFamily M := fun j ↦ (K j, c j)
  have hT (i : M) (hi : i < D) : T.values i =
      if ValidWeightRow B A (R.values i) then R.values i else q := by
    ext j
    have h := hs j i hi
    change T.entry j i = _
    by_cases hv : ValidWeightRow B A (R.values i)
    · simpa only [T, entry, f, Matrix.cons_val_zero, hv, ite_true, values] using h
    · simpa only [T, entry, f, Matrix.cons_val_zero, hv, ite_false] using h
  refine ⟨T, ?_, ?_⟩
  · intro i hi
    rw [hT i hi]
    split_ifs with h
    · exact h
    · exact hq
  · intro i hi hvalid
    rw [hT i hi, ite_eq_left hvalid]

end RawWeightFamily

end Pigeonhole_Principle
