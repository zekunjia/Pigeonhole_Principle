module

public import Pigeonhole_Principle.CertifiedTableDefinitions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def pairPolynomialBoundTerm {m : ℕ} (tx tz : L2Term m) : L2Term m :=
  .add (.add (.mul (.add tx tz) (.add (.add tx tz) .one))
    (.mul (.add .one .one) tz)) .one

@[simp] theorem eval_pairPolynomialBoundTerm {m : ℕ} (v : Fin m → M)
    (tx tz : L2Term m) :
    (pairPolynomialBoundTerm tx tz).eval v =
      (tx.eval v + tz.eval v) * (tx.eval v + tz.eval v + 1) + 2 * tz.eval v + 1 := by
  simp [pairPolynomialBoundTerm, one_add_one_eq_two]

def pairBitFormula {m k : ℕ} (tT tx tz : L2Term m) : L2Formula m k :=
  .bdExLt (pairPolynomialBoundTerm tx tz)
    (.and (mPairEqFormula tx.lift tz.lift (.var (Fin.last m)))
      (bitMEqFormula tT.lift (.var (Fin.last m)) .one))

theorem isSigma0_pairBitFormula {m k : ℕ} (tT tx tz : L2Term m) :
    (pairBitFormula (k := k) tT tx tz).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_mPairEqFormula _ _ _) (isSigma0_bitMEqFormula _ _ _))

theorem holds_pairBitFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (tT tx tz : L2Term m) :
    (pairBitFormula tT tx tz).Holds v S ↔
      bitM (tT.eval v) (mPair (tx.eval v) (tz.eval v)) = 1 := by
  simp only [pairBitFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, holds_bitMEqFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, L2Term.eval_one, Fin.snoc_last]
  constructor
  · rintro ⟨q, _hq, hpair, hbit⟩
    rw [hpair]
    exact hbit
  · intro hbit
    refine ⟨mPair (tx.eval v) (tz.eval v), ?_, rfl, hbit⟩
    rw [eval_pairPolynomialBoundTerm]
    exact lt_of_le_of_lt (mPair_le_polynomial hI0 _ _) (ExpArith.lt_add_one _)

def tableBoundTerm {m : ℕ} (ta tW : L2Term m) : L2Term m :=
  let b := .add ta tW
  .add (.add (.mul (.add b b) (.add (.add b b) .one)) b) .one

@[simp] theorem eval_tableBoundTerm {m : ℕ} (v : Fin m → M) (ta tW : L2Term m) :
    (tableBoundTerm ta tW).eval v = tableBound (ta.eval v) (tW.eval v) := rfl

def tableSupportFormula {m k : ℕ} (ta tA tW tT : L2Term m) : L2Formula m k :=
  .and (.lt tT (.exp2 (tableBoundTerm ta tW)))
    (.bdAllLt (tableBoundTerm ta tW)
      (.imp (bitMEqFormula tT.lift (.var (Fin.last m)) .one)
        (.bdExLt ta.lift
          (.bdExLt tW.lift.lift
            (.and (bitMEqFormula tA.lift.lift.lift
              (.var (Fin.last (m + 1)).castSucc) .one)
              (mPairEqFormula (.var (Fin.last (m + 1)).castSucc)
                (.var (Fin.last (m + 2)))
                (.var (Fin.last m).castSucc.castSucc)))))))

theorem isSigma0_tableSupportFormula {m k : ℕ} (ta tA tW tT : L2Term m) :
    (tableSupportFormula (k := k) ta tA tW tT).IsSigma0 :=
  .and (.lt _ _) (.bdAllLt _ (.imp (isSigma0_bitMEqFormula _ _ _)
    (.bdExLt _ (.bdExLt _ (.and (isSigma0_bitMEqFormula _ _ _)
      (isSigma0_mPairEqFormula _ _ _))))))

theorem holds_tableSupportFormula_iff (hI0 : ModelsISigma 0 M ∅) {m k : ℕ}
    (v : Fin m → M) (S : Fin k → Set M) (ta tA tW tT : L2Term m) :
    (tableSupportFormula ta tA tW tT).Holds v S ↔
      TableSupport (ta.eval v) (tA.eval v) (tW.eval v) (tT.eval v) := by
  simp only [tableSupportFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdAllLt, L2Formula.holds_imp, L2Formula.holds_bdExLt,
    holds_bitMEqFormula_iff hI0, holds_mPairEqFormula_iff hI0,
    L2Term.eval_exp2, eval_tableBoundTerm, L2Term.eval_lift,
    L2Term.eval_var, L2Term.eval_one, Fin.snoc_castSucc, Fin.snoc_last,
    TableSupport]

end Pigeonhole_Principle
