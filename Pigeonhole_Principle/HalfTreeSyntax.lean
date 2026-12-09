module

public import Pigeonhole_Principle.PredicateSubstitution

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.HalfSyntax

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness

universe u
variable {M : Type u} [ExpArith M]

def liftTest {m k : ℕ} (p : UniformBoundedPredicate.{u} m) : L2Formula m k :=
  p.formula.mapParams Fin.elim0

theorem holds_liftTest {m k : ℕ} (h0 : ModelsISigma 0 M ∅) (p : UniformBoundedPredicate.{u} m)
    (v : Fin m → M) (S : Fin k → Set M) : (liftTest p).Holds v S ↔ p.eval v := by
  rw [liftTest,L2Formula.holds_mapParams]
  have e : S ∘ Fin.elim0 = emptySetAssignment M := Subsingleton.elim ..
  rw [e]
  exact p.holds_iff h0 v

noncomputable def tree : L2Formula 0 1 :=
  ((L2Formula.mem 0 (.var 0)).imp ((liftTest.{u} (Uniform.valid (.var 0))).and
    (((liftTest.{u} (Uniform.prefixAt (.var 1) (.var 0))).imp (.mem 0 (.var 1))).all))).all

theorem holds_tree (h0 : ModelsISigma 0 M ∅) (S : Fin 1 → Set M) :
    tree.{u}.Holds Fin.elim0 S ↔ IsTree (fun x ↦ x ∈ S 0) := by
  simp only [tree,L2Formula.holds_all,L2Formula.holds_imp,L2Formula.holds_and,L2Formula.holds_mem,
    L2Term.eval_var,holds_liftTest h0,Uniform.eval_valid,Uniform.eval_prefixAt,UniformBoundedFunction.eval_var]
  rfl

noncomputable def halfCut : UniformBoundedPredicate.{u} 2 :=
  (UniformBoundedPredicate.lt (.var 1) (UniformBoundedFunction.var 0).exp2.exp2).and
    (.le (UniformBoundedFunction.var 0).exp2 ((UniformBoundedFunction.const 2).mul
      ((UniformBoundedFunction.var 0).exp2.card (.var 1))))

noncomputable def selected : UniformBoundedPredicate.{u} 3 :=
  (UniformBoundedPredicate.lt (.var 2) (UniformBoundedFunction.var 0).exp2).and
    (.eq ((UniformBoundedFunction.var 1).bit (.var 2)) (.const 1))

noncomputable def positive : L2Formula 0 1 :=
  let atNode : L2Formula 3 1 := ((liftTest.{u} (.eq (.var 3) (Uniform.mk (.var 0) (.var 2)))).and
    (.mem 0 (.var 3))).ex
  ((liftTest.{u} halfCut).and (((liftTest.{u} selected).imp atNode).all)).ex.all

def HalfLevels (T : M → Prop) : Prop :=
  ∀ l, ∃ A < exp2 (exp2 l), (∀ i < exp2 l, bitM A i = 1 → T (mk l i)) ∧
    exp2 l ≤ 2 * cardMask (exp2 l) A

theorem holds_positive (h0 : ModelsISigma 0 M ∅) (S : Fin 1 → Set M) :
    positive.{u}.Holds Fin.elim0 S ↔ HalfLevels (fun x ↦ x ∈ S 0) := by
  simp only [positive,L2Formula.holds_all,L2Formula.holds_ex,L2Formula.holds_imp,L2Formula.holds_and,
    L2Formula.holds_mem,L2Term.eval_var,holds_liftTest h0,halfCut,selected,Uniform.eval_mk,
    UniformBoundedPredicate.eval_and,UniformBoundedPredicate.eval_lt,UniformBoundedPredicate.eval_eq,
    UniformBoundedPredicate.eval_le,UniformBoundedFunction.eval_exp2,UniformBoundedFunction.eval_mul,
    UniformBoundedFunction.eval_const,UniformBoundedFunction.eval_var,UniformBoundedFunction.eval_card,
    UniformBoundedFunction.eval_bit,Nat.cast_ofNat,Nat.cast_one]
  change (∀ l : M, ∃ A, (A < exp2 (exp2 l) ∧ exp2 l ≤ 2*cardMask (exp2 l) A) ∧
    ∀ i, (i < exp2 l ∧ bitM A i = 1) → ∃ j, j = mk l i ∧ j ∈ S 0) ↔ _
  simp only [exists_eq_left,and_imp,HalfLevels]
  exact forall_congr' (fun _ ↦ exists_congr (fun _ ↦ by tauto))

noncomputable def path : L2Formula 0 2 :=
  ((SentenceMatrix.prefixSetPredicate.{u}.formula.mapParams (fun _ ↦ (1 : Fin 2))).imp
    (.mem 0 (.var 0))).all

theorem holds_path (h0 : ModelsISigma 0 M ∅) (S : Fin 2 → Set M) (am : Amenable (S 1)) :
    path.{u}.Holds Fin.elim0 S ↔ IsPath (fun x ↦ x ∈ S 0) (S 1) := by
  have sets : S ∘ (fun _ : Fin 1 ↦ (1 : Fin 2)) = ![S 1] := by ext i; fin_cases i; rfl
  simp only [path,L2Formula.holds_all,L2Formula.holds_imp,L2Formula.holds_mapParams,sets,
    L2Formula.holds_mem,L2Term.eval_var]
  change (∀ x : M, OracleHolds SentenceMatrix.prefixSetPredicate.formula (Fin.snoc Fin.elim0 x) (S 1) →
    x ∈ S 0) ↔ _
  simp only [SentenceMatrix.prefixSetPredicate.holds_iff h0,SentenceMatrix.eval_prefixSetPredicate]
  exact ⟨fun h ↦ ⟨am,h⟩,And.right⟩

end Pigeonhole_Principle.HalfMeasureTrees.HalfSyntax
