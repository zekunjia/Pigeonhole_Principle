module

public import Pigeonhole_Principle.Arithmetic
public import Foundation.FirstOrder.Arithmetic.Exponential.Exp

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder Arithmetic Bounding HierarchySymbol
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Canonical

variable (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[instance_reducible] noncomputable def expansion : ExpArith M where
  toCommSemiring := inferInstance
  toLinearOrder := inferInstance
  toIsStrictOrderedRing := inferInstance
  toCanonicallyOrderedAdd := inferInstance
  toSuccAddOrder :=
    { SuccOrder.ofSuccLeIff (fun x : M ↦ x + 1) Arithmetic.succ_le_iff_lt with
      succ_eq_add_one := fun _ ↦ rfl }
  exp2 := Exp.exp
  exp2_zero := Arithmetic.exp_zero
  exp2_succ x := by rw [Arithmetic.exp_succ, two_mul]
  exp2_add x y := Arithmetic.exp_of_exponential
    ((Arithmetic.exponential_exp x).add_mul (Arithmetic.exponential_exp y))
  exp2_mono := fun _ _ h ↦ Arithmetic.exp_monotone_le.mpr h
  lt_exp2 := Arithmetic.lt_exp

attribute [local instance] expansion

variable {M}

theorem term_definable {m : ℕ} (t : L2Term m) :
    𝚺ᴬ₁.DefinableFunction (fun v : Fin m → M ↦ t.eval v) := by
  induction t with
  | var i => exact DefinableFunction.var i
  | zero => exact DefinableFunction.const 0
  | one => exact DefinableFunction.const 1
  | add s t ihs iht => exact DefinableFunction₂.comp ihs iht
  | mul s t ihs iht => exact DefinableFunction₂.comp ihs iht
  | exp2 t ih =>
      change 𝚺ᴬ₁.DefinableFunction (fun v : Fin m → M ↦ Exp.exp (t.eval v))
      exact DefinableFunction₁.comp ih

omit [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem snoc_retraction {m : ℕ} {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]}
    {P : (Fin (m + 1) → M) → Prop} (h : ℌ.Definable P) :
    ℌ.Definable (fun w : Fin (m + 1) → M ↦
      P (Fin.snoc (fun i ↦ w i.succ) (w 0))) := by
  apply (h.retraction (Fin.snoc Fin.succ 0)).of_iff
  intro w
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

private theorem bounded_definable_aux : ∀ {m k : ℕ} {ψ : L2Formula m k}, ψ.IsSigma0 → k = 0 →
      ∀ S : Fin k → Set M,
        𝚫ᴬ₁.Definable (fun v : Fin m → M ↦ ψ.Holds v S) := by
    intro m k ψ hψ
    induction hψ with
    | falsum => intro _ S; exact Definable.const
    | eq s t => intro _ S; exact Definable.comp₂ (term_definable s) (term_definable t)
    | le s t => intro _ S; exact Definable.comp₂ (term_definable s) (term_definable t)
    | mem j t => intro hk S; subst hk; exact Fin.elim0 j
    | imp hφ hψ ihφ ihψ => intro hk S; exact (ihφ hk S).impDelta (ihψ hk S)
    | bdAllLe b hφ ih =>
        intro hk S
        exact (Definable.arithmetic_ball_le (term_definable b)
          (snoc_retraction (ih hk S))).of_iff
          (fun v ↦ L2Formula.holds_bdAllLe v S b _)
    | bdExLe b hφ ih =>
        intro hk S
        exact (Definable.arithmetic_bexs_le (term_definable b)
          (snoc_retraction (ih hk S))).of_iff
          (fun v ↦ L2Formula.holds_bdExLe v S b _)

theorem bounded_definable {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma0) :
    𝚫ᴬ₁.Definable (fun v : Fin m → M ↦ FOHolds φ v) :=
  bounded_definable_aux hφ rfl (emptySetAssignment M)

private theorem exClosure_definable {n : ℕ}
    {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ → k = 0 →
      ∀ S : Fin k → Set M,
        𝚺ᴬ_[n + 1].Definable (fun v : Fin m → M ↦ φ.Holds v S))
    {m k : ℕ} {φ : L2Formula m k} (hφ : L2Formula.IsExClosure P φ)
    (hk : k = 0) (S : Fin k → Set M) :
    𝚺ᴬ_[n + 1].Definable (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h => exact hP h hk S
  | ex h ih =>
      exact (Definable.exs (snoc_retraction (ih hk S))).of_iff
        (fun v ↦ L2Formula.holds_ex v S _)

private theorem allClosure_definable {n : ℕ}
    {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ → k = 0 →
      ∀ S : Fin k → Set M,
        𝚷ᴬ_[n + 1].Definable (fun v : Fin m → M ↦ φ.Holds v S))
    {m k : ℕ} {φ : L2Formula m k} (hφ : L2Formula.IsAllClosure P φ)
    (hk : k = 0) (S : Fin k → Set M) :
    𝚷ᴬ_[n + 1].Definable (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h => exact hP h hk S
  | all h ih => exact Definable.all (snoc_retraction (ih hk S))

private theorem hierarchy_definable_aux :
    ∀ (n : ℕ) (b : Bool) {m k : ℕ} {φ : L2Formula m k},
      L2Formula.IsHier b (n + 1) φ → k = 0 →
      ∀ S : Fin k → Set M,
        (if b then 𝚺ᴬ_[n + 1] else 𝚷ᴬ_[n + 1]).Definable
          (fun v : Fin m → M ↦ φ.Holds v S)
  | 0, true, _, _, _, hφ, hk, S =>
      exClosure_definable (fun h hz S ↦ (bounded_definable_aux h hz S).of_delta) hφ hk S
  | 0, false, _, _, _, hφ, hk, S =>
      allClosure_definable (fun h hz S ↦ (bounded_definable_aux h hz S).of_delta) hφ hk S
  | n + 1, true, _, _, _, hφ, hk, S =>
      exClosure_definable (fun h hz S ↦
        (hierarchy_definable_aux n false h hz S).of_lt (Nat.lt_succ_self (n + 1))) hφ hk S
  | n + 1, false, _, _, _, hφ, hk, S =>
      allClosure_definable (fun h hz S ↦
        (hierarchy_definable_aux n true h hz S).of_lt (Nat.lt_succ_self (n + 1))) hφ hk S

theorem sigma_definable {n m : ℕ} (hn : 1 ≤ n) {φ : FOFormula m}
    (hφ : φ.IsSigma n) :
    𝚺ᴬ_[n].Definable (fun v : Fin m → M ↦ FOHolds φ v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hierarchy_definable_aux n true hφ rfl (emptySetAssignment M)

theorem pi_definable {n m : ℕ} (hn : 1 ≤ n) {φ : FOFormula m}
    (hφ : φ.IsPi n) :
    𝚷ᴬ_[n].Definable (fun v : Fin m → M ↦ FOHolds φ v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hierarchy_definable_aux n false hφ rfl (emptySetAssignment M)

theorem expansion_modelsISigma {n : ℕ} (hn : 1 ≤ n)
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺 n] : ModelsFirstOrderISigma n M := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro m φ hφ v h0 hs
  have hdef := sigma_definable (M := M) (Nat.succ_pos n) hφ
  have hp : 𝚺ᴬ_[n + 1].DefinablePred (fun x : M ↦ FOHolds φ (Fin.snoc v x)) := by
    let f : Fin (m + 1) → (Fin 1 → M) → M :=
      fun i w ↦ (Fin.snoc v (w 0) : Fin (m + 1) → M) i
    have hf : ∀ i, 𝚺ᴬ_[n + 1].DefinableFunction (f i) := by
      intro i
      cases i using Fin.lastCases with
      | last => simpa only [f, Fin.snoc_last] using
          (DefinableFunction.var (ℌ := 𝚺ᴬ_[n + 1]) (V := M) (0 : Fin 1))
      | cast i => simpa only [f, Fin.snoc_castSucc] using
          (DefinableFunction.const (ℌ := 𝚺ᴬ_[n + 1]) (k := 1) (v i))
    exact Definable.substitution (m := n) (V := M) (f := f) hdef hf
  exact InductionOnHierarchy.succ_induction 𝚺 (n + 1) hp h0 hs

end Canonical

variable {M : Type*} [ORingStructure M]

@[instance_reducible] noncomputable def expansionOfISigma (n : ℕ) (hn : 1 ≤ n)
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺 n] : ExpArith M :=
  let _ : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
    Arithmetic.models_InductionOnPrenexHierarchy_of_le (Γ := 𝚺) hn
  expansion M

theorem expansionOfISigma_models (n : ℕ) (hn : 1 ≤ n)
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺 n] :
    @ModelsFirstOrderISigma n M (expansionOfISigma n hn) := by
  let _ : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
    Arithmetic.models_InductionOnPrenexHierarchy_of_le (Γ := 𝚺) hn
  intro m φ hφ v h0 hs x
  exact expansion_modelsISigma (M := M) hn φ hφ v h0 hs x

end Pigeonhole_Principle.OrdinaryArithmetic
