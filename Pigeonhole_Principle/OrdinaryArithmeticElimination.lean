module

public import Pigeonhole_Principle.OrdinaryArithmeticExpansion
public import Pigeonhole_Principle.OrdinaryArithmeticTranslation
public import Pigeonhole_Principle.OrdinaryArithmeticIdentification

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder Arithmetic Bounding HierarchySymbol
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem ordinaryBlockHierarchy_rew {ξ ζ : Type*} {n q s : ℕ} {b : Bool}
    {φ : ArithmeticSemiformula ξ n} (hφ : ordinaryBlockHierarchy b s φ)
    (ω : Rew ℒₒᵣ ξ n ζ q) : ordinaryBlockHierarchy b s (ω ▹ φ) := by
  induction s generalizing b n q with
  | zero => exact hφ.rew ω
  | succ s ih =>
      cases b with
      | false =>
          change OrdinaryAllClosure _ φ at hφ
          induction hφ generalizing q with
          | base h => exact .base (ih h ω)
          | all h ihφ => exact .all (ihφ ω.q)
      | true =>
          change OrdinaryExClosure _ φ at hφ
          induction hφ generalizing q with
          | base h => exact .base (ih h ω)
          | ex h ihφ => exact .ex (ihφ ω.q)

def BlockDefinable {M : Type*} [ORingStructure M] (b : Bool) (s : ℕ) {m : ℕ}
    (P : (Fin m → M) → Prop) : Prop :=
  ∃ φ : ArithmeticSemiformula M m,
    ordinaryBlockHierarchy b s φ ∧ ∀ v, P v ↔ φ.Eval v id

namespace BlockDefinable

variable {M : Type*} [ORingStructure M] {b : Bool} {s m q : ℕ}
    {P Q : (Fin m → M) → Prop}

theorem of_iff (hP : BlockDefinable b s P) (h : ∀ v, Q v ↔ P v) :
    BlockDefinable b s Q := by
  obtain ⟨φ, hφ, heφ⟩ := hP
  exact ⟨φ, hφ, fun v ↦ (h v).trans (heφ v)⟩

theorem retraction (hP : BlockDefinable b s P) (ρ : Fin m → Fin q) :
    BlockDefinable b s (fun v : Fin q → M ↦ P (fun i ↦ v (ρ i))) := by
  obtain ⟨φ, hφ, heφ⟩ := hP
  refine ⟨Rew.subst (fun i ↦ .bvar (ρ i)) ▹ φ, ordinaryBlockHierarchy_rew hφ _, ?_⟩
  intro v
  simpa only [Semiformula.eval_substs, Function.comp_def, Semiterm.val_bvar] using
    heφ (fun i ↦ v (ρ i))

theorem exists_finite_parameters (hP : BlockDefinable b s P) :
    ∃ p : ℕ, ∃ φ : ArithmeticSemiformula (Fin p) m,
      ordinaryBlockHierarchy b s φ ∧
        ∃ a : Fin p → M, ∀ v, P v ↔ φ.Eval v a := by
  classical
  let _ : Inhabited M := ⟨0⟩
  obtain ⟨φ, hφ, heφ⟩ := hP
  let p := φ.fvarList.length + 1
  let ρ : M → Fin p := fun x ↦ ⟨φ.idxOfFVar x, Nat.lt_succ_of_le List.idxOf_le_length⟩
  refine ⟨p, Rew.rewriteMap ρ ▹ φ, ordinaryBlockHierarchy_rew hφ _,
    (fun i ↦ φ.enumerateFVar i.val), ?_⟩
  intro v
  rw [Semiformula.eval_rewriteMap]
  exact (heφ v).trans (Semiformula.eval_enumerateFVar_idxOfFVar_eq_id φ v).symm

theorem specialize_prefix {p : ℕ} {P : (Fin (p + m) → M) → Prop}
    (hP : BlockDefinable b s P) (a : Fin p → M) :
    BlockDefinable b s (fun v : Fin m → M ↦ P (Fin.append a v)) := by
  obtain ⟨φ, hφ, heφ⟩ := hP
  let σ : Fin (p + m) → ArithmeticSemiterm M m :=
    Fin.addCases (fun i ↦ .fvar (a i)) Semiterm.bvar
  refine ⟨Rew.subst σ ▹ φ, ordinaryBlockHierarchy_rew hφ _, ?_⟩
  intro v
  rw [Semiformula.eval_substs]
  have hσ : (Semiterm.val v id ∘ σ) = Fin.append a v := by
    funext i
    cases i using Fin.addCases <;> simp [σ]
  rw [hσ]
  exact heφ (Fin.append a v)

theorem exCons {P : (Fin (m + 1) → M) → Prop}
    (hP : BlockDefinable true (s + 1) P) :
    BlockDefinable true (s + 1) (fun v : Fin m → M ↦ ∃ x, P (Fin.cons x v)) := by
  obtain ⟨φ, hφ, heφ⟩ := hP
  refine ⟨.exs φ, .ex hφ, ?_⟩
  intro v
  exact exists_congr fun x ↦ heφ (Fin.cons x v)

theorem allCons {P : (Fin (m + 1) → M) → Prop}
    (hP : BlockDefinable false (s + 1) P) :
    BlockDefinable false (s + 1) (fun v : Fin m → M ↦ ∀ x, P (Fin.cons x v)) := by
  obtain ⟨φ, hφ, heφ⟩ := hP
  refine ⟨.all φ, .all hφ, ?_⟩
  intro v
  exact forall_congr' fun x ↦ heφ (Fin.cons x v)

theorem exSnoc {P : (Fin (m + 1) → M) → Prop}
    (hP : BlockDefinable true (s + 1) P) :
    BlockDefinable true (s + 1) (fun v : Fin m → M ↦ ∃ x, P (Fin.snoc v x)) := by
  apply ((hP.retraction (Fin.snoc Fin.succ 0)).exCons).of_iff
  intro v
  apply exists_congr
  intro x
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

theorem allSnoc {P : (Fin (m + 1) → M) → Prop}
    (hP : BlockDefinable false (s + 1) P) :
    BlockDefinable false (s + 1) (fun v : Fin m → M ↦ ∀ x, P (Fin.snoc v x)) := by
  apply ((hP.retraction (Fin.snoc Fin.succ 0)).allCons).of_iff
  intro v
  apply forall_congr'
  intro x
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

theorem sigma_of_pi (hP : BlockDefinable false s P) : BlockDefinable true (s + 1) P := by
  obtain ⟨φ, hφ, heφ⟩ := hP
  exact ⟨φ, .base hφ, heφ⟩

theorem pi_of_sigma (hP : BlockDefinable true s P) : BlockDefinable false (s + 1) P := by
  obtain ⟨φ, hφ, heφ⟩ := hP
  exact ⟨φ, .base hφ, heφ⟩

end BlockDefinable

section Canonical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

attribute [local instance] expansion

theorem bounded_block_definable {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma0) (b : Bool) :
    BlockDefinable b 1 (fun v : Fin m → M ↦ FOHolds φ v) := by
  cases b with
  | false =>
      obtain ⟨ψ, hψ, heψ⟩ := PrenexDefinable.of_definable (Γ := 𝚷) (Γ' := 𝚺)
        ((bounded_definable (M := M) hφ).of_delta : 𝚷ᴬ₁.Definable _)
      exact ⟨ψ, prenex_isBlock hψ, fun v ↦ (heψ v).symm⟩
  | true =>
      obtain ⟨ψ, hψ, heψ⟩ := PrenexDefinable.of_definable (Γ := 𝚺) (Γ' := 𝚺)
        ((bounded_definable (M := M) hφ).of_delta : 𝚺ᴬ₁.Definable _)
      exact ⟨ψ, prenex_isBlock hψ, fun v ↦ (heψ v).symm⟩

private theorem bounded_block_aux {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0)
    (hk : k = 0) (S : Fin k → Set M) (b : Bool) :
    BlockDefinable b 1 (fun v : Fin m → M ↦ φ.Holds v S) := by
  subst k
  have hS : S = emptySetAssignment M := setAssignment_eq_empty S
  subst S
  exact bounded_block_definable hφ b

private theorem exClosure_block {n : ℕ}
    {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ → k = 0 →
      ∀ S : Fin k → Set M,
        BlockDefinable true (n + 1) (fun v : Fin m → M ↦ φ.Holds v S))
    {m k : ℕ} {φ : L2Formula m k} (hφ : L2Formula.IsExClosure P φ)
    (hk : k = 0) (S : Fin k → Set M) :
    BlockDefinable true (n + 1) (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h => exact hP h hk S
  | ex h ih =>
      exact (ih hk S).exSnoc.of_iff (fun v ↦ L2Formula.holds_ex v S _)

private theorem allClosure_block {n : ℕ}
    {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ → k = 0 →
      ∀ S : Fin k → Set M,
        BlockDefinable false (n + 1) (fun v : Fin m → M ↦ φ.Holds v S))
    {m k : ℕ} {φ : L2Formula m k} (hφ : L2Formula.IsAllClosure P φ)
    (hk : k = 0) (S : Fin k → Set M) :
    BlockDefinable false (n + 1) (fun v : Fin m → M ↦ φ.Holds v S) := by
  induction hφ with
  | base h => exact hP h hk S
  | all h ih => exact (ih hk S).allSnoc

private theorem hierarchy_block_aux :
    ∀ (n : ℕ) (b : Bool) {m k : ℕ} {φ : L2Formula m k},
      L2Formula.IsHier b (n + 1) φ → k = 0 →
      ∀ S : Fin k → Set M,
        BlockDefinable b (n + 1) (fun v : Fin m → M ↦ φ.Holds v S)
  | 0, true, _, _, _, hφ, hk, S =>
      exClosure_block (fun h hz S ↦ bounded_block_aux h hz S true) hφ hk S
  | 0, false, _, _, _, hφ, hk, S =>
      allClosure_block (fun h hz S ↦ bounded_block_aux h hz S false) hφ hk S
  | n + 1, true, _, _, _, hφ, hk, S =>
      exClosure_block (fun h hz S ↦
        (hierarchy_block_aux n false h hz S).sigma_of_pi) hφ hk S
  | n + 1, false, _, _, _, hφ, hk, S =>
      allClosure_block (fun h hz S ↦
        (hierarchy_block_aux n true h hz S).pi_of_sigma) hφ hk S

theorem sigma_block_definable {n m : ℕ} (hn : 1 ≤ n) {φ : FOFormula m}
    (hφ : φ.IsSigma n) :
    BlockDefinable true n (fun v : Fin m → M ↦ FOHolds φ v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hierarchy_block_aux n true hφ rfl (emptySetAssignment M)

theorem pi_block_definable {n m : ℕ} (hn : 1 ≤ n) {φ : FOFormula m}
    (hφ : φ.IsPi n) :
    BlockDefinable false n (fun v : Fin m → M ↦ FOHolds φ v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hierarchy_block_aux n false hφ rfl (emptySetAssignment M)

end Canonical

section Original

variable {M : Type*} [ExpArith M]
attribute [local instance] reduct

theorem sigma_block_definable_original (hI1 : ModelsFirstOrderISigma 1 M)
    {n m : ℕ} (hn : 1 ≤ n) {φ : FOFormula m} (hφ : φ.IsSigma n) :
    BlockDefinable true n (fun v : Fin m → M ↦ FOHolds φ v) := by
  let _ := reduct_modelsISigma hI1
  have h := @sigma_block_definable M (reduct M) (reduct_modelsISigma hI1) n m hn φ hφ
  exact h.of_iff (fun v ↦ (foHolds_reexpanded_iff hI1 φ v).symm)

theorem pi_block_definable_original (hI1 : ModelsFirstOrderISigma 1 M)
    {n m : ℕ} (hn : 1 ≤ n) {φ : FOFormula m} (hφ : φ.IsPi n) :
    BlockDefinable false n (fun v : Fin m → M ↦ FOHolds φ v) := by
  let _ := reduct_modelsISigma hI1
  have h := @pi_block_definable M (reduct M) (reduct_modelsISigma hI1) n m hn φ hφ
  exact h.of_iff (fun v ↦ (foHolds_reexpanded_iff hI1 φ v).symm)

end Original

end Pigeonhole_Principle.OrdinaryArithmetic
