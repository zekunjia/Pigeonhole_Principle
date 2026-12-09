module

public import Pigeonhole_Principle.TableSupportFormulas
public import Pigeonhole_Principle.TableConcentrationDefinitions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def tableRemainingFormula {m k : ℕ} (ta tA tW tT tH : L2Term m) : L2Formula m k :=
  .and (.lt tH (.exp2 ta))
    (.bdAllLt ta
      ((bitMEqFormula tH.lift (.var (Fin.last m)) .one).iff
        (.and (bitMEqFormula tA.lift (.var (Fin.last m)) .one)
          (.not (.bdExLt tW.lift
            (pairBitFormula tT.lift.lift
              (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))))))))

theorem isSigma0_tableRemainingFormula {m k : ℕ} (ta tA tW tT tH : L2Term m) :
    (tableRemainingFormula (k := k) ta tA tW tT tH).IsSigma0 :=
  .and (.lt _ _) (.bdAllLt _ ((isSigma0_bitMEqFormula _ _ _).iff
    (.and (isSigma0_bitMEqFormula _ _ _)
      (.not (.bdExLt _ (isSigma0_pairBitFormula _ _ _))))))

theorem holds_tableRemainingFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (ta tA tW tT tH : L2Term m) :
    (tableRemainingFormula ta tA tW tT tH).Holds v S ↔
      TableRemaining (ta.eval v) (tA.eval v) (tW.eval v) (tT.eval v) (tH.eval v) := by
  simp only [tableRemainingFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdAllLt, L2Formula.holds_iff, L2Formula.holds_not,
    L2Formula.holds_bdExLt, holds_bitMEqFormula_iff hI0, holds_pairBitFormula_iff hI0,
    L2Term.eval_exp2, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_one,
    Fin.snoc_castSucc, Fin.snoc_last, TableRemaining]

def rowSumStepFormula {m k : ℕ} (tA tK tc tL td tx : L2Term m) : L2Formula m k :=
  .bdExLt (.exp2 tL)
    (.bdExLt (.add .one .one)
      (.bdExLt (.exp2 tK.lift.lift)
        (let ts : L2Term (m + 3) := .var (Fin.last m).castSucc.castSucc
         let tb : L2Term (m + 3) := .var (Fin.last (m + 1)).castSucc
         let tw : L2Term (m + 3) := .var (Fin.last (m + 2))
         .and (seqAtEqFormula tL.lift.lift.lift td.lift.lift.lift tx.lift.lift.lift ts)
           (.and (bitMEqFormula tA.lift.lift.lift tx.lift.lift.lift tb)
             (.and (seqAtEqFormula tK.lift.lift.lift tc.lift.lift.lift
               tx.lift.lift.lift tw)
               (seqAtEqFormula tL.lift.lift.lift td.lift.lift.lift
                 (.add tx.lift.lift.lift .one) (.add ts (.mul tb tw))))))))

theorem isSigma0_rowSumStepFormula {m k : ℕ} (tA tK tc tL td tx : L2Term m) :
    (rowSumStepFormula (k := k) tA tK tc tL td tx).IsSigma0 :=
  .bdExLt _ (.bdExLt _ (.bdExLt _
    (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (.and (isSigma0_bitMEqFormula _ _ _)
        (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))))))

theorem holds_rowSumStepFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tA tK tc tL td tx : L2Term m) :
    (rowSumStepFormula tA tK tc tL td tx).Holds v S ↔
      seqAt (tL.eval v) (td.eval v) (tx.eval v + 1) =
        seqAt (tL.eval v) (td.eval v) (tx.eval v) +
          bitM (tA.eval v) (tx.eval v) * seqAt (tK.eval v) (tc.eval v) (tx.eval v) := by
  simp only [rowSumStepFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_seqAtEqFormula_iff hI0, holds_bitMEqFormula_iff hI0,
    L2Term.eval_exp2, L2Term.eval_lift, L2Term.eval_add, L2Term.eval_mul,
    L2Term.eval_one, L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last,
    one_add_one_eq_two]
  constructor
  · rintro ⟨s, _hs, b, _hb, w, _hw, hs, hb, hw, hnext⟩
    rwa [← hs, ← hb, ← hw] at hnext
  · intro hnext
    exact ⟨_, seqAt_lt hI0 _ _ _, _, lt_of_le_of_lt (bitM_le_one hI0 _ _) one_lt_two,
      _, seqAt_lt hI0 _ _ _, rfl, rfl, rfl, hnext⟩

def codedRowSumFormula {m k : ℕ} (tB tA tK tc tL td : L2Term m) : L2Formula m k :=
  .and (.lt td (.exp2 (.mul tL (.add tB .one))))
    (.and (seqAtEqFormula tL td .zero .zero)
      (.bdAllLt tB
        (rowSumStepFormula tA.lift tK.lift tc.lift tL.lift td.lift (.var (Fin.last m)))))

theorem isSigma0_codedRowSumFormula {m k : ℕ} (tB tA tK tc tL td : L2Term m) :
    (codedRowSumFormula (k := k) tB tA tK tc tL td).IsSigma0 :=
  .and (.lt _ _) (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (.bdAllLt _ (isSigma0_rowSumStepFormula _ _ _ _ _ _)))

theorem holds_codedRowSumFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tB tA tK tc tL td : L2Term m) :
    (codedRowSumFormula tB tA tK tc tL td).Holds v S ↔
      CodedRowSum (tB.eval v) (tA.eval v) (tK.eval v) (tc.eval v) (tL.eval v) (td.eval v) := by
  simp only [codedRowSumFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdAllLt, holds_seqAtEqFormula_iff hI0, holds_rowSumStepFormula_iff hI0,
    L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add, L2Term.eval_one,
    L2Term.eval_zero, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, CodedRowSum]

def seqScaledLtFormula {m k : ℕ} (tFactor tJ te ta tL td : L2Term m) : L2Formula m k :=
  .bdExLt (.exp2 tJ)
    (.bdExLt (.exp2 tL.lift)
      (.and (seqAtEqFormula tJ.lift.lift te.lift.lift ta.lift.lift
        (.var (Fin.last m).castSucc))
        (.and (seqAtEqFormula tL.lift.lift td.lift.lift ta.lift.lift
          (.var (Fin.last (m + 1))))
          (.lt (.mul tFactor.lift.lift (.var (Fin.last m).castSucc))
            (.var (Fin.last (m + 1)))))))

theorem isSigma0_seqScaledLtFormula {m k : ℕ} (tFactor tJ te ta tL td : L2Term m) :
    (seqScaledLtFormula (k := k) tFactor tJ te ta tL td).IsSigma0 :=
  .bdExLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (.and (isSigma0_seqAtEqFormula _ _ _ _) (.lt _ _))))

theorem holds_seqScaledLtFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tFactor tJ te ta tL td : L2Term m) :
    (seqScaledLtFormula tFactor tJ te ta tL td).Holds v S ↔
      tFactor.eval v * seqAt (tJ.eval v) (te.eval v) (ta.eval v) <
        seqAt (tL.eval v) (td.eval v) (ta.eval v) := by
  simp only [seqScaledLtFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    L2Formula.holds_lt, holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2,
    L2Term.eval_lift, L2Term.eval_mul, L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨r, _hr, s, _hs, hr, hs, hlt⟩
    rwa [← hr, ← hs] at hlt
  · intro hlt
    exact ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _, rfl, rfl, hlt⟩

def seqPositiveFormula {m k : ℕ} (tL td ta : L2Term m) : L2Formula m k :=
  .bdExLt (.exp2 tL)
    (.and (seqAtEqFormula tL.lift td.lift ta.lift (.var (Fin.last m)))
      (.lt .zero (.var (Fin.last m))))

theorem isSigma0_seqPositiveFormula {m k : ℕ} (tL td ta : L2Term m) :
    (seqPositiveFormula (k := k) tL td ta).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (.lt _ _))

theorem holds_seqPositiveFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tL td ta : L2Term m) :
    (seqPositiveFormula tL td ta).Holds v S ↔
      0 < seqAt (tL.eval v) (td.eval v) (ta.eval v) := by
  simp only [seqPositiveFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    L2Formula.holds_lt, holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2,
    L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero, Fin.snoc_last]
  constructor
  · rintro ⟨r, _hr, hr, hpos⟩
    rwa [← hr] at hpos
  · intro hpos
    exact ⟨_, seqAt_lt hI0 _ _ _, rfl, hpos⟩

end Pigeonhole_Principle
