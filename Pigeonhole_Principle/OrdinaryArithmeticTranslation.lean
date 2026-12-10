module

/-
Portions adapted from FormalizedFormalLogic/Foundation,
Foundation/FirstOrder/Arithmetic/PeanoMinus/Basic.lean,
revision 1a233b4f9b1ca44146563c55fa36c5567dd9fab9.
Copyright 2026 Formalized Formal Logic
Local adaptation: `PeanoMinus.models_PeanoMinus` for the natural numbers is
generalized to the ordinary-language reduct of an arbitrary `ExpArith` model.
The adapted portions are licensed under Apache-2.0; see vendor/Foundation/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.Arithmetic
public import Foundation.FirstOrder.Arithmetic.Schemata

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FFL.FirstOrder

universe u

@[instance_reducible] noncomputable def reduct (M : Type*) [ExpArith M] : FFL.ORingStructure M where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  lt := (· < ·)

attribute [local instance] reduct

def translateTerm {ξ : Type*} {n q : ℕ} (ρ : ξ → L2Term q)
    (σ : Fin n → L2Term q) : ArithmeticSemiterm ξ n → L2Term q
  | .bvar i => σ i
  | .fvar x => ρ x
  | .func Language.ORing.Func.zero _ => .zero
  | .func Language.ORing.Func.one _ => .one
  | .func Language.ORing.Func.add v => .add (translateTerm ρ σ (v 0)) (translateTerm ρ σ (v 1))
  | .func Language.ORing.Func.mul v => .mul (translateTerm ρ σ (v 0)) (translateTerm ρ σ (v 1))

theorem eval_translateTerm {ξ : Type*} {n q : ℕ} (ρ : ξ → L2Term q)
    (σ : Fin n → L2Term q) (t : ArithmeticSemiterm ξ n)
    {M : Type*} [ExpArith M] (v : Fin q → M) :
    (translateTerm ρ σ t).eval v =
      t.val (fun i ↦ (σ i).eval v) (fun x ↦ (ρ x).eval v) := by
  induction t with
  | bvar i => rfl
  | fvar x => rfl
  | func f w ih =>
      cases f
      · rfl
      · rfl
      · exact congrArg₂ (· + ·) (ih 0) (ih 1)
      · exact congrArg₂ (· * ·) (ih 0) (ih 1)

def liftBounds {n q : ℕ} (σ : Fin n → L2Term q) : Fin (n + 1) → L2Term (q + 1) :=
  Fin.cons (.var (Fin.last q)) (fun i ↦ (σ i).lift)

theorem eval_liftBounds {n q : ℕ} (σ : Fin n → L2Term q)
    {M : Type*} [ExpArith M] (v : Fin q → M) (x : M) :
    (fun i ↦ (liftBounds σ i).eval (Fin.snoc v x)) =
      Matrix.vecCons x (fun i ↦ (σ i).eval v) := by
  funext i
  cases i using Fin.cases <;> simp [liftBounds]

theorem eval_liftFree {ξ : Type*} {q : ℕ} (ρ : ξ → L2Term q)
    {M : Type*} [ExpArith M] (v : Fin q → M) (x : M) :
    (fun i ↦ (ρ i).lift.eval (Fin.snoc v x)) = (fun i ↦ (ρ i).eval v) := by
  funext i
  simp

def Represents {ξ : Type*} {n q : ℕ} (φ : ArithmeticSemiformula ξ n)
    (ρ : ξ → L2Term q) (σ : Fin n → L2Term q) (ψ : FOFormula q) : Prop :=
  ∀ (M : Type u) [ExpArith M] (v : Fin q → M),
    FOHolds ψ v ↔ φ.Eval (fun i ↦ (σ i).eval v) (fun x ↦ (ρ x).eval v)

inductive OrdinaryExClosure {ξ : Type*}
    (P : ∀ {n : ℕ}, ArithmeticSemiformula ξ n → Prop) :
    ∀ {n : ℕ}, ArithmeticSemiformula ξ n → Prop
  | base {n : ℕ} {φ : ArithmeticSemiformula ξ n} : P φ → OrdinaryExClosure P φ
  | ex {n : ℕ} {φ : ArithmeticSemiformula ξ (n + 1)} :
      OrdinaryExClosure P φ → OrdinaryExClosure P (.exs φ)

inductive OrdinaryAllClosure {ξ : Type*}
    (P : ∀ {n : ℕ}, ArithmeticSemiformula ξ n → Prop) :
    ∀ {n : ℕ}, ArithmeticSemiformula ξ n → Prop
  | base {n : ℕ} {φ : ArithmeticSemiformula ξ n} : P φ → OrdinaryAllClosure P φ
  | all {n : ℕ} {φ : ArithmeticSemiformula ξ (n + 1)} :
      OrdinaryAllClosure P φ → OrdinaryAllClosure P (.all φ)

def ordinaryBlockHierarchy {ξ : Type*} : Bool → ℕ → ∀ {n : ℕ},
    ArithmeticSemiformula ξ n → Prop
  | _, 0, _, φ => ℬ[<, ℒₒᵣ].Closure φ
  | true, s + 1, _, φ => OrdinaryExClosure (fun {_} ψ ↦ ordinaryBlockHierarchy false s ψ) φ
  | false, s + 1, _, φ => OrdinaryAllClosure (fun {_} ψ ↦ ordinaryBlockHierarchy true s ψ) φ

theorem exists_bounded_translation {ξ : Type*} {n : ℕ} {φ : ArithmeticSemiformula ξ n}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    ∀ {q : ℕ} (ρ : ξ → L2Term q) (σ : Fin n → L2Term q),
      ∃ ψ : FOFormula q, ψ.IsSigma0 ∧ Represents.{u} φ ρ σ ψ := by
  intro q ρ σ
  refine Bounding.Closure.arithmetic_induction (P := fun n φ ↦
    ∀ {q : ℕ} (ρ : ξ → L2Term q) (σ : Fin n → L2Term q),
      ∃ ψ : FOFormula q, ψ.IsSigma0 ∧ Represents.{u} φ ρ σ ψ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n φ hφ ρ σ
  · intro n q ρ σ
    refine ⟨.top, .top, ?_⟩
    intro M _ v
    simp [FOHolds]
  · intro n q ρ σ
    refine ⟨.falsum, .falsum, ?_⟩
    intro M _ v
    simp [FOHolds]
  · intro n t₁ t₂ q ρ σ
    refine ⟨.eq (translateTerm ρ σ t₁) (translateTerm ρ σ t₂), .eq _ _, ?_⟩
    intro M _ v
    change (translateTerm ρ σ t₁).eval v = (translateTerm ρ σ t₂).eval v ↔ _
    simp only [eval_translateTerm, Semiformula.eval_rel, Function.comp_def]
    rfl
  · intro n t₁ t₂ q ρ σ
    refine ⟨(L2Formula.eq (translateTerm ρ σ t₁) (translateTerm ρ σ t₂)).not,
      (L2Formula.IsSigma0.eq _ _).not, ?_⟩
    intro M _ v
    simp only [FOHolds, L2Formula.holds_not, L2Formula.holds_eq, eval_translateTerm,
      Semiformula.eval_nrel, Function.comp_def]
    rfl
  · intro n t₁ t₂ q ρ σ
    refine ⟨.lt (translateTerm ρ σ t₁) (translateTerm ρ σ t₂), .lt _ _, ?_⟩
    intro M _ v
    simp only [FOHolds, L2Formula.holds_lt, eval_translateTerm,
      Semiformula.eval_rel, Function.comp_def]
    rfl
  · intro n t₁ t₂ q ρ σ
    refine ⟨(L2Formula.lt (translateTerm ρ σ t₁) (translateTerm ρ σ t₂)).not,
      (L2Formula.IsSigma0.lt _ _).not, ?_⟩
    intro M _ v
    simp only [FOHolds, L2Formula.holds_not, L2Formula.holds_lt, eval_translateTerm,
      Semiformula.eval_nrel, Function.comp_def]
    rfl
  · intro n φ χ _ _ ihφ ihχ q ρ σ
    obtain ⟨ψ, hψ, heψ⟩ := ihφ ρ σ
    obtain ⟨θ, hθ, heθ⟩ := ihχ ρ σ
    refine ⟨ψ.and θ, hψ.and hθ, ?_⟩
    intro M _ v
    exact (L2Formula.holds_and ψ θ v _).trans (and_congr (heψ M v) (heθ M v))
  · intro n φ χ _ _ ihφ ihχ q ρ σ
    obtain ⟨ψ, hψ, heψ⟩ := ihφ ρ σ
    obtain ⟨θ, hθ, heθ⟩ := ihχ ρ σ
    refine ⟨ψ.or θ, hψ.or hθ, ?_⟩
    intro M _ v
    exact (L2Formula.holds_or ψ θ v _).trans (or_congr (heψ M v) (heθ M v))
  · intro n t φ _ ih q ρ σ
    obtain ⟨ψ, hψ, heψ⟩ := ih (fun x ↦ (ρ x).lift) (liftBounds σ)
    refine ⟨.bdAllLt (translateTerm ρ σ t) ψ, hψ.bdAllLt _, ?_⟩
    intro M _ v
    change FOHolds (.bdAllLt (translateTerm ρ σ t) ψ) v ↔ (φ.ballLT t).Eval _ _
    simp only [FOHolds, L2Formula.holds_bdAllLt, Semiformula.eval_ballLT, eval_translateTerm]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    simpa only [eval_liftBounds, eval_liftFree] using heψ M (Fin.snoc v x)
  · intro n t φ _ ih q ρ σ
    obtain ⟨ψ, hψ, heψ⟩ := ih (fun x ↦ (ρ x).lift) (liftBounds σ)
    refine ⟨.bdExLt (translateTerm ρ σ t) ψ, hψ.bdExLt _, ?_⟩
    intro M _ v
    change FOHolds (.bdExLt (translateTerm ρ σ t) ψ) v ↔ (φ.bexsLT t).Eval _ _
    simp only [FOHolds, L2Formula.holds_bdExLt, Semiformula.eval_bexsLT, eval_translateTerm]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    simpa only [eval_liftBounds, eval_liftFree] using heψ M (Fin.snoc v x)

theorem prenex_isBlock {ξ : Type*} {n s : ℕ} {b : Bool}
    {φ : ArithmeticSemiformula ξ n}
    (hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy (if b then 𝚺 else 𝚷) s φ) :
    ordinaryBlockHierarchy b s φ := by
  induction s generalizing b n with
  | zero => exact Bounding.PrenexHierarchy.zero_iff_bounded.mp hφ
  | succ s ih =>
    cases b
    · obtain ⟨ψ, hψ, rfl⟩ := Bounding.PrenexHierarchy.pi_succ_iff.mp hφ
      exact OrdinaryAllClosure.all (.base (ih (b := true) hψ))
    · obtain ⟨ψ, hψ, rfl⟩ := Bounding.PrenexHierarchy.sigma_succ_iff.mp hφ
      exact OrdinaryExClosure.ex (.base (ih (b := false) hψ))

theorem exists_block_translation {ξ : Type*} {n s : ℕ} {b : Bool}
    {φ : ArithmeticSemiformula ξ n} (hφ : ordinaryBlockHierarchy b s φ) :
    ∀ {q : ℕ} (ρ : ξ → L2Term q) (σ : Fin n → L2Term q),
      ∃ ψ : FOFormula q, L2Formula.IsHier b s ψ ∧ Represents.{u} φ ρ σ ψ := by
  induction s generalizing b n with
  | zero => exact exists_bounded_translation hφ
  | succ s ih =>
    cases b
    · change OrdinaryAllClosure (fun {_} χ ↦ ordinaryBlockHierarchy true s χ) φ at hφ
      intro q ρ σ
      induction hφ generalizing q with
      | base hχ =>
        obtain ⟨ψ, hψ, heψ⟩ := ih hχ ρ σ
        exact ⟨ψ, .base hψ, heψ⟩
      | @all n χ _ ihχ =>
        obtain ⟨ψ, hψ, heψ⟩ := ihχ (fun x ↦ (ρ x).lift) (liftBounds σ)
        refine ⟨ψ.all, .all hψ, ?_⟩
        intro M _ v
        change (∀ x, FOHolds ψ (Fin.snoc v x)) ↔
          (∀ x, χ.Eval (Matrix.vecCons x (fun i ↦ (σ i).eval v)) (fun i ↦ (ρ i).eval v))
        apply forall_congr'
        intro x
        simpa only [eval_liftBounds, eval_liftFree] using heψ M (Fin.snoc v x)
    · change OrdinaryExClosure (fun {_} χ ↦ ordinaryBlockHierarchy false s χ) φ at hφ
      intro q ρ σ
      induction hφ generalizing q with
      | base hχ =>
        obtain ⟨ψ, hψ, heψ⟩ := ih hχ ρ σ
        exact ⟨ψ, .base hψ, heψ⟩
      | @ex n χ _ ihχ =>
        obtain ⟨ψ, hψ, heψ⟩ := ihχ (fun x ↦ (ρ x).lift) (liftBounds σ)
        refine ⟨ψ.ex, .ex hψ, ?_⟩
        intro M _ v
        simp only [FOHolds, L2Formula.holds_ex]
        change (∃ x, FOHolds ψ (Fin.snoc v x)) ↔
          (∃ x, χ.Eval (Matrix.vecCons x (fun i ↦ (σ i).eval v)) (fun i ↦ (ρ i).eval v))
        apply exists_congr
        intro x
        simpa only [eval_liftBounds, eval_liftFree] using heψ M (Fin.snoc v x)

theorem exists_induction_translation {s : ℕ} {b : Bool}
    {φ : ArithmeticSemiproposition 1} (hφ : ordinaryBlockHierarchy b s φ) :
    ∃ ψ : FOFormula (φ.fvSup + 1), L2Formula.IsHier b s ψ ∧
      ∀ (M : Type u) [ExpArith M] (f : ℕ → M) (x : M),
        FOHolds ψ (Fin.snoc (fun i : Fin φ.fvSup ↦ f i) x) ↔ φ.Eval ![x] f := by
  let ρ : ℕ → L2Term (φ.fvSup + 1) := fun i ↦
    if h : i < φ.fvSup then .var (Fin.castSucc ⟨i, h⟩) else .zero
  let σ : Fin 1 → L2Term (φ.fvSup + 1) := fun _ ↦ .var (Fin.last φ.fvSup)
  obtain ⟨ψ, hψ, heψ⟩ := exists_block_translation hφ ρ σ
  refine ⟨ψ, hψ, ?_⟩
  intro M _ f x
  have hb : (fun i ↦ (σ i).eval (Fin.snoc (fun j : Fin φ.fvSup ↦ f j) x)) = ![x] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [σ]
  rw [heψ M, hb]
  apply Semiformula.eval_iff_of_funEqOn
  intro i hi
  simp only [ρ, dite_eq_left (Semiformula.lt_fvSup_of_fvar? hi), L2Term.eval_var]
  exact Fin.snoc_castSucc _ _ _

theorem reduct_induction {M : Type u} [ExpArith M] {s : ℕ}
    (hI : ModelsFirstOrderISigma s M) {φ : ArithmeticSemiproposition 1}
    (hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s φ) (f : ℕ → M) :
    φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) → ∀ x, φ.Eval ![x] f := by
  obtain ⟨ψ, hψ, heψ⟩ := exists_induction_translation (prenex_isBlock (b := true) hφ)
  intro h0 hs x
  exact (heψ M f x).mp (hI ψ hψ (fun i ↦ f i)
    ((heψ M f 0).mpr h0) (fun y hy ↦ (heψ M f (y + 1)).mpr (hs y ((heψ M f y).mp hy))) x)

theorem reduct_modelsPeanoMinus (M : Type*) [ExpArith M] :
    M↓[ℒₒᵣ] ⊧* Arithmetic.PeanoMinus := ⟨by
  intro τ h
  rcases h <;> simp [models_iff, Semiformula.eval_bexsLTSucc]
  case addAssoc => intros; exact add_assoc _ _ _
  case addComm => intros; exact add_comm _ _
  case mulAssoc => intros; exact mul_assoc _ _ _
  case mulComm => intros; exact mul_comm _ _
  case addEqOfLt =>
    intro a b hab
    obtain ⟨c, hc⟩ := exists_add_of_le (le_of_lt hab)
    refine ⟨c, ?_, hc.symm⟩
    rw [hc]
    exact le_add_self
  case oneLeOfZeroLt =>
    intro a ha
    simpa using ExpArith.add_one_le_iff.mpr ha
  case mulLtMul => intro a b c hab hc; exact mul_lt_mul_of_pos_right hab hc
  case distr => intros; exact mul_add _ _ _
  case ltTrans => intro a b c; exact lt_trans
  case ltTri => intros; exact lt_trichotomy _ _
  case equal h =>
    have hEq : M↓[ℒₒᵣ] ⊧* (FirstOrder.Theory.Eq ℒₒᵣ) := inferInstance
    exact models_theory_iff.mp hEq _ h⟩

theorem reduct_modelsISigma {M : Type u} [ExpArith M] {s : ℕ}
    (hI : ModelsFirstOrderISigma s M) : M↓[ℒₒᵣ] ⊧* Arithmetic.ISigma s := by
  rw [Arithmetic.ISigma, Arithmetic.InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff]
  refine ⟨reduct_modelsPeanoMinus M, ?_⟩
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  simpa [models_iff, Semiformula.eval_univCl, Arithmetic.succInd,
    Semiformula.eval_substs, Matrix.constant_eq_singleton] using reduct_induction hI hφ

end Pigeonhole_Principle.OrdinaryArithmetic
