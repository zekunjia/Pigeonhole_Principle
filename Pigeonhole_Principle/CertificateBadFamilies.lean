module

public import Pigeonhole_Principle.UniformBinaryStrings
public import Pigeonhole_Principle.CertificatePredicates

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

def PairFamily (s : M) : Prop :=
  (∀ m < s + 1, bitM s m = 1 → Valid (mUnpair1 m)) ∧
    ∀ m < s + 1, ∀ m' < s + 1, bitM s m = 1 → bitM s m' = 1 →
      m ≠ m' → ¬ Prefix (mUnpair1 m) (mUnpair1 m')

def IsPairCoverMask (s L A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ x < exp2 L, bitM A x = 1 ↔
    ∃ m < s + 1, bitM s m = 1 ∧ Prefix (mUnpair1 m) (mk L x)

noncomputable def pairCoverPredicate : UniformBoundedPredicate.{u} 3 :=
  ((UniformBoundedPredicate.eq (.bit (.var 0) (.var 3)) (.const 1)).and
    (BinaryString.Uniform.prefixAt (.unpairLeft (.var 3))
      (.pair (.var 1) (.var 2)))).exBound ((UniformBoundedFunction.var 0).add (.const 1))

theorem eval_pairCoverPredicate (v : Fin 3 → M) :
    pairCoverPredicate.eval v ↔
      ∃ m < v 0 + 1, bitM (v 0) m = 1 ∧ Prefix (mUnpair1 m) (mk (v 1) (v 2)) := by
  simp only [pairCoverPredicate, UniformBoundedPredicate.eval_exBound,
    UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_const, Nat.cast_one, UniformBoundedPredicate.eval_and,
    UniformBoundedPredicate.eval_eq, UniformBoundedFunction.eval_bit,
    BinaryString.Uniform.eval_prefixAt, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_pair]
  rfl

theorem exists_pairCoverFunction :
    ∃ F : UniformBoundedFunction.{u} 2,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (s L : M),
        IsPairCoverMask s L (F.eval ![s, L]) := by
  obtain ⟨F, hF⟩ := pairCoverPredicate.exists_mask (UniformBoundedFunction.var 1).exp2
  refine ⟨F, fun {M} _ hI0 s L ↦ ?_⟩
  obtain ⟨hbound, hbits⟩ := hF hI0 ![s, L]
  refine ⟨hbound, fun x hx ↦ (hbits x hx).trans ?_⟩
  exact eval_pairCoverPredicate (Fin.snoc ![s, L] x)

noncomputable def pairCoverFunction : UniformBoundedFunction.{u} 2 :=
  Classical.choose exists_pairCoverFunction

theorem pairCoverFunction_spec (hI0 : ModelsISigma 0 M ∅) (s L : M) :
    IsPairCoverMask s L (pairCoverFunction.eval ![s, L]) :=
  Classical.choose_spec exists_pairCoverFunction hI0 s L

def Bad (k s : M) : Prop := PairFamily s ∧
  exp2 (s + 1) < exp2 k * cardMask (exp2 (s + 1)) (pairCoverFunction.eval ![s, s + 1])

noncomputable def pairFamilyPredicate : UniformBoundedPredicate.{u} 1 :=
  (((UniformBoundedPredicate.eq (.bit (.var 0) (.var 1)) (.const 1)).imp
    (BinaryString.Uniform.valid (.unpairLeft (.var 1)))).allBound
      ((UniformBoundedFunction.var 0).add (.const 1))).and
    (((((UniformBoundedPredicate.eq (.bit (.var 0) (.var 1)) (.const 1)).and
        ((UniformBoundedPredicate.eq (.bit (.var 0) (.var 2)) (.const 1)).and
          (UniformBoundedPredicate.eq (.var 1) (.var 2)).not)).imp
        (BinaryString.Uniform.prefixAt (.unpairLeft (.var 1)) (.unpairLeft (.var 2))).not).allBound
      ((UniformBoundedFunction.var 0).add (.const 1))).allBound
      ((UniformBoundedFunction.var 0).add (.const 1)))

theorem eval_pairFamilyPredicate (v : Fin 1 → M) :
    pairFamilyPredicate.eval v ↔ PairFamily (v 0) := by
  simp only [pairFamilyPredicate, UniformBoundedPredicate.eval_and,
    UniformBoundedPredicate.eval_allBound, UniformBoundedFunction.eval_add,
    UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_const, Nat.cast_one,
    UniformBoundedPredicate.eval_imp, UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_bit, BinaryString.Uniform.eval_valid,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedPredicate.eval_not,
    BinaryString.Uniform.eval_prefixAt]
  simp only [PairFamily, and_imp]
  rfl

noncomputable def badPredicate : UniformBoundedPredicate.{u} 2 :=
  (pairFamilyPredicate.comp ![.var 1]).and
    (UniformBoundedPredicate.lt ((UniformBoundedFunction.var 1).add (.const 1)).exp2
      ((UniformBoundedFunction.var 0).exp2.mul
        (.card ((UniformBoundedFunction.var 1).add (.const 1)).exp2
          (pairCoverFunction.comp ![.var 1, (UniformBoundedFunction.var 1).add (.const 1)]))))

theorem eval_badPredicate (v : Fin 2 → M) : badPredicate.eval v ↔ Bad (v 0) (v 1) := by
  simp only [badPredicate, UniformBoundedPredicate.eval_and, UniformBoundedPredicate.eval_comp,
    eval_pairFamilyPredicate, UniformBoundedFunction.eval_var, Matrix.cons_val_zero,
    UniformBoundedPredicate.eval_lt, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_const, Nat.cast_one,
    UniformBoundedFunction.eval_mul, UniformBoundedFunction.eval_card,
    UniformBoundedFunction.eval_comp]
  change (PairFamily (v 1) ∧ exp2 (v 1 + 1) < exp2 (v 0) *
    cardMask (exp2 (v 1 + 1)) (pairCoverFunction.eval _)) ↔ _
  have hv : (fun j ↦ (![UniformBoundedFunction.var 1,
      (UniformBoundedFunction.var 1).add (.const 1)] j).eval v) = ![v 1, v 1 + 1] := by
    funext j
    fin_cases j <;> simp
  rw [hv]
  rfl

theorem bad_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 2 → M ↦ Bad (v 0) (v 1)) :=
  (badPredicate.definable hI0).congr eval_badPredicate

end Pigeonhole_Principle.Certificate
