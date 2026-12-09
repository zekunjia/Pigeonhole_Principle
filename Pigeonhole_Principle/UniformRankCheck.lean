module

public import Pigeonhole_Principle.RankCertificateChecks
public import Pigeonhole_Principle.UniformBoundedPredicates

@[expose] public section

namespace Pigeonhole_Principle

universe u

noncomputable def uniformRankBitSet {r : ℕ} (mask index : UniformBoundedFunction.{u} r) :
    UniformBoundedPredicate.{u} r :=
  .eq (.bit mask index) (.const 1)

noncomputable def uniformRankCheck : UniformBoundedPredicate.{u} 8 :=
  let earlier : UniformBoundedPredicate 10 :=
    (UniformBoundedPredicate.lt (.pair (.var 9) (.var 8)) (.pair (.var 6) (.var 2))).and
      (uniformRankBitSet (.var 5) (.pair (.var 8) (.var 9)))
  let predecessor : UniformBoundedPredicate 9 :=
    (uniformRankBitSet (.var 1) (.var 8)).and (earlier.exBound (.var 4))
  let selected : UniformBoundedPredicate 9 := uniformRankBitSet (.var 7) (.var 8)
  let exactMask := ((selected.imp predecessor).and (predecessor.imp selected)).allBound (.var 0)
  let least := ((uniformRankBitSet (.var 5) (.pair (.var 2) (.var 8))).not).allBound (.var 6)
  let member := (UniformBoundedPredicate.lt (.var 2) (.var 0)).and (uniformRankBitSet (.var 1) (.var 2))
  member.and <| (UniformBoundedPredicate.lt (.var 6) (.var 4)).and <|
    (UniformBoundedPredicate.lt (.pair (.var 6) (.var 2)) (.var 4)).and <|
    (uniformRankBitSet (.var 5) (.pair (.var 2) (.var 6))).and <| least.and <|
    (UniformBoundedPredicate.lt (.var 7) (.exp2 (.var 0))).and <|
    exactMask.and (.eq (.card (.var 0) (.var 7)) (.var 3))

theorem uniformRankCheck_iff {n : ℕ} {M : Type u} [ExpArith M] (S : WitnessSystem n M)
    (x y W T z D : M) :
    uniformRankCheck.eval ![S.bound, S.code, x, y, W, T, z, D] ↔
      RankCertificateCheck S x y W T z D := by
  simp only [uniformRankCheck, uniformRankBitSet, UniformBoundedPredicate.eval_and,
    UniformBoundedPredicate.eval_imp, UniformBoundedPredicate.eval_not,
    UniformBoundedPredicate.eval_lt, UniformBoundedPredicate.eval_eq,
    UniformBoundedPredicate.eval_allBound, UniformBoundedPredicate.eval_exBound,
    UniformBoundedFunction.eval_bit, UniformBoundedFunction.eval_pair,
    UniformBoundedFunction.eval_card, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_const,
    Nat.cast_one, ← iff_iff_implies_and_implies]
  rfl

end Pigeonhole_Principle
