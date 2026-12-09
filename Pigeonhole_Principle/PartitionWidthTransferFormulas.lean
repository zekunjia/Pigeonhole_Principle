module

public import Pigeonhole_Principle.PartitionCutoffCoding
public import Pigeonhole_Principle.TableSupportFormulas

@[expose] public section

namespace Pigeonhole_Principle.PartitionWidthTransfer

open ExpArith ComparisonFormula

variable {M : Type*} [ExpArith M]

def orderedTableBitFormula {m k : ℕ} (tT tx ty tz : L2Term m) : L2Formula m k :=
  .bdExLt (pairPolynomialBoundTerm tx ty)
    (.and (mPairEqFormula tx.lift ty.lift (.var (Fin.last m)))
      (pairBitFormula tT.lift (.var (Fin.last m)) tz.lift))

theorem isSigma0_orderedTableBitFormula {m k : ℕ} (tT tx ty tz : L2Term m) :
    (orderedTableBitFormula (k := k) tT tx ty tz).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_mPairEqFormula _ _ _) (isSigma0_pairBitFormula _ _ _))

theorem holds_orderedTableBitFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT tx ty tz : L2Term m) :
    (orderedTableBitFormula tT tx ty tz).Holds v S ↔
      bitM (tT.eval v) (mPair (mPair (tx.eval v) (ty.eval v)) (tz.eval v)) = 1 := by
  simp only [orderedTableBitFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, holds_pairBitFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  constructor
  · rintro ⟨q, _, heq, hbit⟩
    rw [heq]
    exact hbit
  · intro hbit
    refine ⟨mPair (tx.eval v) (ty.eval v), ?_, rfl, hbit⟩
    rw [eval_pairPolynomialBoundTerm]
    exact lt_of_le_of_lt (mPair_le_polynomial hI0 _ _) (ExpArith.lt_add_one _)

def tableBitFormula {m k : ℕ} (tT tx ty tz : L2Term m) : L2Formula m k :=
  .or (.and (.le tx ty) (orderedTableBitFormula tT tx ty tz))
    (.and (.lt ty tx) (orderedTableBitFormula tT ty tx tz))

theorem isSigma0_tableBitFormula {m k : ℕ} (tT tx ty tz : L2Term m) :
    (tableBitFormula (k := k) tT tx ty tz).IsSigma0 :=
  .or (.and (.le _ _) (isSigma0_orderedTableBitFormula _ _ _ _))
    (.and (.lt _ _) (isSigma0_orderedTableBitFormula _ _ _ _))

theorem holds_tableBitFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT tx ty tz : L2Term m) :
    (tableBitFormula tT tx ty tz).Holds v S ↔
      bitM (tT.eval v) (mPair (unorderedPair (tx.eval v) (ty.eval v)) (tz.eval v)) = 1 := by
  simp only [tableBitFormula, L2Formula.holds_or, L2Formula.holds_and,
    L2Formula.holds_le, L2Formula.holds_lt, holds_orderedTableBitFormula_iff hI0]
  by_cases h : tx.eval v ≤ ty.eval v
  · simp only [h, not_lt_of_ge h, false_and, or_false, true_and,
      unorderedPair_of_le h]
  · have h' := lt_of_not_ge h
    rw [unorderedPair_comm, unorderedPair_of_le h'.le]
    simp only [h, h', false_and, true_and, false_or]

def tableCutoffFormula {m k : ℕ} (tT tB tx ty : L2Term m) : L2Formula m k :=
  .or (.eq tx ty) (.not (.bdExLt tB
    (tableBitFormula tT.lift tx.lift ty.lift (.var (Fin.last m)))))

theorem isSigma0_tableCutoffFormula {m k : ℕ} (tT tB tx ty : L2Term m) :
    (tableCutoffFormula (k := k) tT tB tx ty).IsSigma0 :=
  .or (.eq _ _) (.not (.bdExLt _ (isSigma0_tableBitFormula _ _ _ _)))

theorem holds_tableCutoffFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT tB tx ty : L2Term m) :
    (tableCutoffFormula tT tB tx ty).Holds v S ↔
      TableCutoff (tT.eval v) (tB.eval v) (tx.eval v) (ty.eval v) := by
  simp only [tableCutoffFormula, TableCutoff, L2Formula.holds_or,
    L2Formula.holds_eq, L2Formula.holds_not, L2Formula.holds_bdExLt,
    holds_tableBitFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]

def tableTransitiveFormula {m k : ℕ} (ts tT tB : L2Term m) : L2Formula m k :=
  .bdAllLt ts (.bdAllLt ts.lift (.bdAllLt ts.lift.lift
    (.imp
      (.and (tableCutoffFormula tT.lift.lift.lift tB.lift.lift.lift
        (.var (Fin.last m).castSucc.castSucc) (.var (Fin.last (m + 1)).castSucc))
        (tableCutoffFormula tT.lift.lift.lift tB.lift.lift.lift
          (.var (Fin.last (m + 1)).castSucc) (.var (Fin.last (m + 2)))))
      (tableCutoffFormula tT.lift.lift.lift tB.lift.lift.lift
        (.var (Fin.last m).castSucc.castSucc) (.var (Fin.last (m + 2)))))))

theorem isSigma0_tableTransitiveFormula {m k : ℕ} (ts tT tB : L2Term m) :
    (tableTransitiveFormula (k := k) ts tT tB).IsSigma0 :=
  .bdAllLt _ (.bdAllLt _ (.bdAllLt _ (.imp
    (.and (isSigma0_tableCutoffFormula _ _ _ _) (isSigma0_tableCutoffFormula _ _ _ _))
    (isSigma0_tableCutoffFormula _ _ _ _))))

theorem holds_tableTransitiveFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (ts tT tB : L2Term m) :
    (tableTransitiveFormula ts tT tB).Holds v S ↔
      ∀ x < ts.eval v, ∀ y < ts.eval v, ∀ z < ts.eval v,
        TableCutoff (tT.eval v) (tB.eval v) x y →
          TableCutoff (tT.eval v) (tB.eval v) y z →
            TableCutoff (tT.eval v) (tB.eval v) x z := by
  simp only [tableTransitiveFormula, L2Formula.holds_bdAllLt, L2Formula.holds_imp,
    L2Formula.holds_and, holds_tableCutoffFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, and_imp]

def tableRepresentativesFormula {m k : ℕ} (ts tT tB tA : L2Term m) : L2Formula m k :=
  .and (.lt tA (.exp2 ts)) (.bdAllLt ts
    ((bitMEqFormula tA.lift (.var (Fin.last m)) .one).iff
      (.bdAllLt (.var (Fin.last m))
        (.not (tableCutoffFormula tT.lift.lift tB.lift.lift
          (.var (Fin.last (m + 1))) (.var (Fin.last m).castSucc))))))

theorem isSigma0_tableRepresentativesFormula {m k : ℕ} (ts tT tB tA : L2Term m) :
    (tableRepresentativesFormula (k := k) ts tT tB tA).IsSigma0 :=
  .and (.lt _ _) (.bdAllLt _ ((isSigma0_bitMEqFormula _ _ _).iff
    (.bdAllLt _ (.not (isSigma0_tableCutoffFormula _ _ _ _)))))

theorem holds_tableRepresentativesFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (ts tT tB tA : L2Term m) :
    (tableRepresentativesFormula ts tT tB tA).Holds v S ↔
      IsClassRepresentatives (ts.eval v) (TableCutoff (tT.eval v) (tB.eval v)) (tA.eval v) := by
  simp only [tableRepresentativesFormula, IsClassRepresentatives, ClassRepresentative,
    L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_bdAllLt,
    L2Formula.holds_iff, L2Formula.holds_not, holds_bitMEqFormula_iff hI0,
    holds_tableCutoffFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
    L2Term.eval_one, L2Term.eval_exp2, Fin.snoc_last, Fin.snoc_castSucc]

def cardLeFormula {m k : ℕ} (ts tA tb : L2Term m) : L2Formula m k :=
  .bdExLe ts (.and (cardMaskEqFormula ts.lift tA.lift (.var (Fin.last m)))
    (.le (.var (Fin.last m)) tb.lift))

theorem isSigma0_cardLeFormula {m k : ℕ} (ts tA tb : L2Term m) :
    (cardLeFormula (k := k) ts tA tb).IsSigma0 :=
  .bdExLe _ (.and (isSigma0_cardMaskEqFormula _ _ _) (.le _ _))

theorem holds_cardLeFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (ts tA tb : L2Term m) :
    (cardLeFormula ts tA tb).Holds v S ↔ cardMask (ts.eval v) (tA.eval v) ≤ tb.eval v := by
  simp only [cardLeFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_cardMaskEqFormula_iff hI0, L2Formula.holds_le,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  constructor
  · rintro ⟨j, _, rfl, hj⟩
    exact hj
  · intro h
    exact ⟨cardMask (ts.eval v) (tA.eval v), cardMask_le hI0 _ _, rfl, h⟩

def tableWidthFormula {m k : ℕ} (ts tT tB tb : L2Term m) : L2Formula m k :=
  .bdExLt (.exp2 ts)
    (.and (tableRepresentativesFormula ts.lift tT.lift tB.lift (.var (Fin.last m)))
      (cardLeFormula ts.lift (.var (Fin.last m)) tb.lift))

theorem isSigma0_tableWidthFormula {m k : ℕ} (ts tT tB tb : L2Term m) :
    (tableWidthFormula (k := k) ts tT tB tb).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_tableRepresentativesFormula _ _ _ _)
    (isSigma0_cardLeFormula _ _ _))

theorem holds_tableWidthFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (ts tT tB tb : L2Term m) :
    (tableWidthFormula ts tT tB tb).Holds v S ↔
      ∃ A : M, IsClassRepresentatives (ts.eval v)
        (TableCutoff (tT.eval v) (tB.eval v)) A ∧ cardMask (ts.eval v) A ≤ tb.eval v := by
  simp only [tableWidthFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_tableRepresentativesFormula_iff hI0, holds_cardLeFormula_iff hI0,
    L2Term.eval_exp2, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  constructor
  · rintro ⟨A, _, hA, hc⟩
    exact ⟨A, hA, hc⟩
  · rintro ⟨A, hA, hc⟩
    exact ⟨A, hA.1, hA, hc⟩

end Pigeonhole_Principle.PartitionWidthTransfer
