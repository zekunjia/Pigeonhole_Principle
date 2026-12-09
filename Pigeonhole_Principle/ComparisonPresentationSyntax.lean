module

public import Pigeonhole_Principle.CutoffComparisonTables
public import Pigeonhole_Principle.TableSupportFormulas

@[expose] public section

namespace Pigeonhole_Principle.ComparisonPresentation

open ExpArith ComparisonFormula

variable {M : Type*} [ExpArith M]

def pairTableBitFormula {m k : ℕ} (tT tx ty tz : L2Term m) : L2Formula m k :=
  .bdExLt (pairPolynomialBoundTerm tx ty)
    (.and (mPairEqFormula tx.lift ty.lift (.var (Fin.last m)))
      (pairBitFormula tT.lift (.var (Fin.last m)) tz.lift))

theorem pairTableBitFormula_isSigma0 {m k : ℕ} (tT tx ty tz : L2Term m) :
    (pairTableBitFormula (k := k) tT tx ty tz).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_mPairEqFormula _ _ _) (isSigma0_pairBitFormula _ _ _))

theorem pairTableBitFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT tx ty tz : L2Term m) :
    (pairTableBitFormula tT tx ty tz).Holds v S ↔
      bitM (tT.eval v) (mPair (mPair (tx.eval v) (ty.eval v)) (tz.eval v)) = 1 := by
  simp only [pairTableBitFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, holds_pairBitFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  constructor
  · rintro ⟨q, _hq, hq, hbit⟩
    simpa only [hq] using hbit
  · intro hbit
    refine ⟨mPair (tx.eval v) (ty.eval v), ?_, rfl, hbit⟩
    rw [eval_pairPolynomialBoundTerm]
    exact lt_of_le_of_lt (mPair_le_polynomial hI0 _ _) (ExpArith.lt_add_one _)

def symmetricTableBitFormula {m k : ℕ} (tT tx ty tz : L2Term m) : L2Formula m k :=
  .or (.and (.le tx ty) (pairTableBitFormula tT tx ty tz))
    (.and (.lt ty tx) (pairTableBitFormula tT ty tx tz))

theorem symmetricTableBitFormula_isSigma0 {m k : ℕ} (tT tx ty tz : L2Term m) :
    (symmetricTableBitFormula (k := k) tT tx ty tz).IsSigma0 :=
  .or (.and (.le _ _) (pairTableBitFormula_isSigma0 _ _ _ _))
    (.and (.lt _ _) (pairTableBitFormula_isSigma0 _ _ _ _))

theorem symmetricTableBitFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT tx ty tz : L2Term m) :
    (symmetricTableBitFormula tT tx ty tz).Holds v S ↔
      bitM (tT.eval v) (mPair (unorderedPair (tx.eval v) (ty.eval v)) (tz.eval v)) = 1 := by
  simp only [symmetricTableBitFormula, L2Formula.holds_or, L2Formula.holds_and,
    L2Formula.holds_le, L2Formula.holds_lt, pairTableBitFormula_iff hI0]
  by_cases hxy : tx.eval v ≤ ty.eval v
  · simp only [hxy, true_and, not_lt.mpr hxy, false_and, or_false,
      unorderedPair_of_le hxy]
  · have hyx := lt_of_not_ge hxy
    simp only [hxy, false_and, hyx, true_and, false_or,
      unorderedPair_comm (tx.eval v) (ty.eval v), unorderedPair_of_le hyx.le]

def tableCutoffFormula {m k : ℕ} (tT tB tx ty : L2Term m) : L2Formula m k :=
  .or (.eq tx ty) (.not (.bdExLt tB
    (symmetricTableBitFormula tT.lift tx.lift ty.lift (.var (Fin.last m)))))

theorem tableCutoffFormula_isSigma0 {m k : ℕ} (tT tB tx ty : L2Term m) :
    (tableCutoffFormula (k := k) tT tB tx ty).IsSigma0 :=
  .or (.eq _ _) (.not (.bdExLt _ (symmetricTableBitFormula_isSigma0 _ _ _ _)))

theorem tableCutoffFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT tB tx ty : L2Term m) :
    (tableCutoffFormula tT tB tx ty).Holds v S ↔
      TableCutoff (tT.eval v) (tB.eval v) (tx.eval v) (ty.eval v) := by
  simp only [tableCutoffFormula, L2Formula.holds_or, L2Formula.holds_eq,
    L2Formula.holds_not, L2Formula.holds_bdExLt, symmetricTableBitFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, TableCutoff]

def tableLambdaFormula {m k : ℕ} (tT ts tx ty tB : L2Term m) : L2Formula m k :=
  .bdExLt ts
    (.and (tableCutoffFormula tT.lift tB.lift (.var (Fin.last m)) tx.lift)
      (.bdAllLt ts.lift
        (.imp (tableCutoffFormula tT.lift.lift tB.lift.lift
          (.var (Fin.last (m + 1))) ty.lift.lift)
          (.lt (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))))))

theorem tableLambdaFormula_isSigma0 {m k : ℕ} (tT ts tx ty tB : L2Term m) :
    (tableLambdaFormula (k := k) tT ts tx ty tB).IsSigma0 :=
  .bdExLt _ (.and (tableCutoffFormula_isSigma0 _ _ _ _)
    (.bdAllLt _ (.imp (tableCutoffFormula_isSigma0 _ _ _ _) (.lt _ _))))

theorem tableLambdaFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT ts tx ty tB : L2Term m) :
    (tableLambdaFormula tT ts tx ty tB).Holds v S ↔
      TableLambda (tT.eval v) (ts.eval v) (tx.eval v) (ty.eval v) (tB.eval v) := by
  simp only [tableLambdaFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    L2Formula.holds_bdAllLt, L2Formula.holds_imp, L2Formula.holds_lt,
    tableCutoffFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc, TableLambda]

def tableColorFormula {m k : ℕ} (tT ts tB tx ty ti : L2Term m) : L2Formula m k :=
  .and (.lt tx ty) (.and (.lt ty ts)
    (.bdExLt tB
      (.and (pairTableBitFormula tT.lift tx.lift ty.lift (.var (Fin.last m)))
        (.and (.bdAllLt (.var (Fin.last m))
          (.not (pairTableBitFormula tT.lift.lift tx.lift.lift ty.lift.lift
            (.var (Fin.last (m + 1))))))
          (.or (.and (.eq ti.lift .zero)
            (tableLambdaFormula tT.lift ts.lift tx.lift ty.lift
              (.add (.var (Fin.last m)) .one)))
            (.and (.eq ti.lift .one)
              (tableLambdaFormula tT.lift ts.lift ty.lift tx.lift
                (.add (.var (Fin.last m)) .one))))))))

theorem tableColorFormula_isSigma0 {m k : ℕ} (tT ts tB tx ty ti : L2Term m) :
    (tableColorFormula (k := k) tT ts tB tx ty ti).IsSigma0 :=
  .and (.lt _ _) (.and (.lt _ _) (.bdExLt _
    (.and (pairTableBitFormula_isSigma0 _ _ _ _)
      (.and (.bdAllLt _ (.not (pairTableBitFormula_isSigma0 _ _ _ _)))
        (.or (.and (.eq _ _) (tableLambdaFormula_isSigma0 _ _ _ _ _))
          (.and (.eq _ _) (tableLambdaFormula_isSigma0 _ _ _ _ _)))))))

theorem tableColorFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT ts tB tx ty ti : L2Term m) :
    (tableColorFormula tT ts tB tx ty ti).Holds v S ↔
      TableColorBelow (tT.eval v) (ts.eval v) (tB.eval v)
        (tx.eval v) (ty.eval v) (ti.eval v) := by
  simp only [tableColorFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdExLt, L2Formula.holds_bdAllLt, L2Formula.holds_not,
    L2Formula.holds_or, L2Formula.holds_eq, pairTableBitFormula_iff hI0,
    tableLambdaFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
    L2Term.eval_zero, L2Term.eval_one, L2Term.eval_add,
    Fin.snoc_last, TableColorBelow]

end Pigeonhole_Principle.ComparisonPresentation
