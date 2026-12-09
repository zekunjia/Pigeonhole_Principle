module

public import Pigeonhole_Principle.InternalTermIteration

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def termIterationStepFormula {m k : ℕ} (t : L2Term 1)
    (tK tc ti : L2Term m) : L2Formula m k :=
  .bdExLt (.exp2 tK)
    (.and (seqAtEqFormula tK.lift tc.lift ti.lift (.var (Fin.last m)))
      (seqAtEqFormula tK.lift tc.lift (.add ti.lift .one)
        (t.subst (fun _ ↦ .var (Fin.last m)))))

theorem isSigma0_termIterationStepFormula {m k : ℕ} (t : L2Term 1)
    (tK tc ti : L2Term m) :
    (termIterationStepFormula (k := k) t tK tc ti).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))

theorem holds_termIterationStepFormula (hI0 : ModelsISigma 0 M ∅)
    {m k : ℕ} (t : L2Term 1) (tK tc ti : L2Term m)
    (v : Fin m → M) (S : Fin k → Set M) :
    (termIterationStepFormula t tK tc ti).Holds v S ↔
      seqAt (tK.eval v) (tc.eval v) (ti.eval v + 1) =
        t.eval ![seqAt (tK.eval v) (tc.eval v) (ti.eval v)] := by
  simp only [termIterationStepFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_lift,
    L2Term.eval_var, L2Term.eval_add, L2Term.eval_one, L2Term.eval_subst,
    Fin.snoc_last]
  have hv (x : M) : (fun _ : Fin 1 ↦ x) = ![x] := by ext i; fin_cases i; rfl
  simp_rw [hv]
  constructor
  · rintro ⟨x, _, hx, hs⟩
    rwa [← hx] at hs
  · intro hs
    exact ⟨_, seqAt_lt hI0 _ _ _, rfl, hs⟩

def termIterationTraceFormula {m k : ℕ} (t : L2Term 1)
    (tg tx tK tc : L2Term m) : L2Formula m k :=
  .and (.lt tc (.exp2 (.mul tK (.add tg .one))))
    (.and (seqAtEqFormula tK tc .zero tx)
      (.bdAllLt tg
        (termIterationStepFormula t tK.lift tc.lift (.var (Fin.last m)))))

theorem isSigma0_termIterationTraceFormula {m k : ℕ} (t : L2Term 1)
    (tg tx tK tc : L2Term m) :
    (termIterationTraceFormula (k := k) t tg tx tK tc).IsSigma0 :=
  .and (.lt _ _) (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (.bdAllLt _ (isSigma0_termIterationStepFormula _ _ _ _)))

theorem holds_termIterationTraceFormula (hI0 : ModelsISigma 0 M ∅)
    {m k : ℕ} (t : L2Term 1) (tg tx tK tc : L2Term m)
    (v : Fin m → M) (S : Fin k → Set M) :
    (termIterationTraceFormula t tg tx tK tc).Holds v S ↔
      TermIterationTrace t (tg.eval v) (tx.eval v) (tK.eval v) (tc.eval v) := by
  simp only [termIterationTraceFormula, TermIterationTrace,
    L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_bdAllLt,
    holds_seqAtEqFormula_iff hI0, holds_termIterationStepFormula hI0,
    L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add, L2Term.eval_one,
    L2Term.eval_zero, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]

def termIterationGraphFormula (t : L2Term 1) : FOFormula 3 :=
  .ex (.ex (.and (termIterationTraceFormula t (.var 0) (.var 1) (.var 3) (.var 4))
    (seqAtEqFormula (.var 3) (.var 4) (.var 0) (.var 2))))

theorem termIterationGraphFormula_isSigma (t : L2Term 1) :
    (termIterationGraphFormula t).IsSigma 1 :=
  .ex (.ex (.base (L2Formula.IsSigma0.and (isSigma0_termIterationTraceFormula _ _ _ _ _)
    (isSigma0_seqAtEqFormula _ _ _ _))))

theorem termIterationGraphFormula_iff (hI0 : ModelsISigma 0 M ∅)
    (t : L2Term 1) (g x y : M) :
    FOHolds (termIterationGraphFormula t) ![g, x, y] ↔ TermIterationGraph t g x y := by
  simp only [termIterationGraphFormula, FOHolds, L2Formula.holds_ex,
    L2Formula.holds_and, holds_termIterationTraceFormula hI0,
    holds_seqAtEqFormula_iff hI0, L2Term.eval_var, TermIterationGraph]
  rfl

end Pigeonhole_Principle
