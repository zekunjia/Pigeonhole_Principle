module

public import Pigeonhole_Principle.OrdinaryRelativeBoundedElimination
public import Pigeonhole_Principle.OrdinaryArithmeticExpansion

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

universe u

private theorem exClosure_translation {n : ℕ}
    {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ →
      ∃ ψ : L2Formula m k, ψ.IsSigma (n + 1) ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ)
    {m k : ℕ} {φ : L2Formula m k} (hφ : L2Formula.IsExClosure P φ) :
    ∃ ψ : L2Formula m k, ψ.IsSigma (n + 1) ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ := by
  induction hφ with
  | base h => exact hP h
  | ex _ ih =>
      obtain ⟨ψ, hψ, hOrd, he⟩ := ih
      refine ⟨ψ.ex, hψ.ex, hOrd.ex, ?_⟩
      intro M _ hI v S
      exact (L2Formula.holds_ex v S ψ).trans
        ((exists_congr fun x ↦ he hI (Fin.snoc v x) S).trans
          (L2Formula.holds_ex v S _).symm)

private theorem allClosure_translation {n : ℕ}
    {P : ∀ {m k : ℕ}, L2Formula m k → Prop}
    (hP : ∀ {m k : ℕ} {φ : L2Formula m k}, P φ →
      ∃ ψ : L2Formula m k, ψ.IsPi (n + 1) ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ)
    {m k : ℕ} {φ : L2Formula m k} (hφ : L2Formula.IsAllClosure P φ) :
    ∃ ψ : L2Formula m k, ψ.IsPi (n + 1) ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ := by
  induction hφ with
  | base h => exact hP h
  | all _ ih =>
      obtain ⟨ψ, hψ, hOrd, he⟩ := ih
      exact ⟨ψ.all, hψ.all, hOrd, fun hI v S ↦ forall_congr' fun x ↦ he hI (Fin.snoc v x) S⟩

private theorem hierarchy_translation :
    ∀ (n : ℕ) (b : Bool) {m k : ℕ} {φ : L2Formula m k},
      L2Formula.IsHier b (n + 1) φ →
      ∃ ψ : L2Formula m k, L2Formula.IsHier b (n + 1) ψ ∧
        FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ
  | 0, true, _, _, _, hφ => exClosure_translation (fun h ↦ exists_bounded_ordinary_sigma h) hφ
  | 0, false, _, _, _, hφ => allClosure_translation (fun h ↦ exists_bounded_ordinary_pi h) hφ
  | n + 1, true, _, _, _, hφ => exClosure_translation (fun h ↦ by
      obtain ⟨ψ, hψ, hOrd, he⟩ := hierarchy_translation n false h
      exact ⟨ψ, L2Formula.IsSigma.of_isPi hψ, hOrd, he⟩) hφ
  | n + 1, false, _, _, _, hφ => allClosure_translation (fun h ↦ by
      obtain ⟨ψ, hψ, hOrd, he⟩ := hierarchy_translation n true h
      exact ⟨ψ, L2Formula.IsPi.of_isSigma hψ, hOrd, he⟩) hφ

theorem exists_ordinary_sigma_translation {n m k : ℕ} (hn : 1 ≤ n)
    {φ : L2Formula m k} (hφ : φ.IsSigma n) :
    ∃ ψ : L2Formula m k, ψ.IsSigma n ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hierarchy_translation n true hφ

theorem exists_ordinary_pi_translation {n m k : ℕ} (hn : 1 ≤ n)
    {φ : L2Formula m k} (hφ : φ.IsPi n) :
    ∃ ψ : L2Formula m k, ψ.IsPi n ∧ FormulaIsOrdinary ψ ∧ RelativeRepresents.{u} φ ψ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hierarchy_translation n false hφ

theorem modelsOrdinaryISigma_iff {M : Type u} [ExpArith M]
    (hI1 : ModelsFirstOrderISigma 1 M) {n : ℕ} (hn : 1 ≤ n) (𝒮 : Set (Set M)) :
    ModelsOrdinaryISigma n M 𝒮 ↔ ModelsISigma n M 𝒮 := by
  constructor
  · intro h m k φ hφ v S hS h0 hs x
    obtain ⟨ψ, hψ, hOrd, he⟩ := exists_ordinary_sigma_translation.{u} hn hφ
    apply (he hI1 (Fin.snoc v x) S).mp
    apply h ψ hψ hOrd v S hS
    · exact (he hI1 (Fin.snoc v 0) S).mpr h0
    · intro a ha
      exact (he hI1 (Fin.snoc v (a + 1)) S).mpr (hs a ((he hI1 (Fin.snoc v a) S).mp ha))
  · intro h m k φ hφ _ v S hS
    exact h φ hφ v S hS

theorem modelsOrdinaryDelta1CA_iff {M : Type u} [ExpArith M]
    (hI1 : ModelsFirstOrderISigma 1 M) (𝒮 : Set (Set M)) :
    ModelsOrdinaryDelta1CA M 𝒮 ↔ ModelsDelta1CA M 𝒮 := by
  constructor
  · intro h m k φ ψ hφ hψ v S hS heq
    obtain ⟨φ', hφ', hOrdφ, heφ⟩ := exists_ordinary_sigma_translation.{u} (n := 1) le_rfl hφ
    obtain ⟨ψ', hψ', hOrdψ, heψ⟩ := exists_ordinary_pi_translation.{u} (n := 1) le_rfl hψ
    have hset := h φ' ψ' hφ' hψ' hOrdφ hOrdψ v S hS
      (fun x ↦ (heφ hI1 (Fin.snoc v x) S).trans ((heq x).trans (heψ hI1 (Fin.snoc v x) S).symm))
    have hsame : {x : M | φ'.Holds (Fin.snoc v x) S} = {x : M | φ.Holds (Fin.snoc v x) S} :=
      Set.ext fun x ↦ heφ hI1 (Fin.snoc v x) S
    exact hsame ▸ hset
  · intro h m k φ ψ hφ hψ _ _ v S hS
    exact h φ ψ hφ hψ v S hS

theorem modelsOrdinaryRCA0_iff {M : Type u} [ExpArith M]
    (hI1 : ModelsFirstOrderISigma 1 M) (𝒮 : Set (Set M)) :
    ModelsOrdinaryRCA0 M 𝒮 ↔ ModelsRCA0 M 𝒮 := by
  constructor
  · rintro ⟨⟨_, hCA⟩, hI⟩
    have hI' : ModelsISigma 1 M 𝒮 := (modelsOrdinaryISigma_iff hI1 le_rfl 𝒮).mp hI
    refine ⟨⟨?_, (modelsOrdinaryDelta1CA_iff hI1 𝒮).mp hCA⟩, hI'⟩
    intro m k φ hφ
    exact hI' φ (.of_isSigma0 hφ)
  · rintro ⟨⟨hI0, hCA⟩, hI1'⟩
    refine ⟨⟨?_, (modelsOrdinaryDelta1CA_iff hI1 𝒮).mpr hCA⟩,
      (modelsOrdinaryISigma_iff hI1 le_rfl 𝒮).mpr hI1'⟩
    intro m k φ hφ _
    exact hI0 φ hφ

section CanonicalOrdinaryModels

open FFL FirstOrder Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

attribute [local instance] OrdinaryArithmetic.expansion

theorem canonical_modelsOrdinaryRCA0_iff (𝒮 : Set (Set M)) :
    ModelsOrdinaryRCA0 M 𝒮 ↔ ModelsRCA0 M 𝒮 :=
  modelsOrdinaryRCA0_iff (OrdinaryArithmetic.expansion_modelsISigma (M := M) le_rfl) 𝒮

end CanonicalOrdinaryModels

end Pigeonhole_Principle.OrdinaryRelative
