module

public import Pigeonhole_Principle.CodedUltrapowerInduction
public import Pigeonhole_Principle.UniformWitnessMatrix

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace CodedUltrapower

variable (a : M) (U : Ultrafilter {i : M // i < a}) (hI0 : ModelsISigma 0 M ∅)

theorem hasLos_ex_pi {n m : ℕ} (hM : ModelsFirstOrderISigma (n + 1) M)
    {φ : FOFormula (m + 1)} (hφ : φ.IsPi n) (ih : HasLos a U hI0 φ) :
    HasLos a U hI0 φ.ex := by
  intro f hf
  simp only [FOHolds, L2Formula.holds_ex]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg, rfl⟩ := exists_definable_representative a U hI0 x
    exact ((hasLos_snoc a U hI0 ih f hf hg).mp hx).mono fun i hi ↦ ⟨g ![i.1], hi⟩
  · intro he
    let fs : Fin (m + 1) → (Fin 2 → M) → M :=
      Fin.snoc (fun j w ↦ f j ![w 0]) (fun w ↦ w 1)
    have hfs : ∀ j, Delta0Function (fs j) :=
      Delta0Function.snocFamily (fun j ↦ (hf j).onVar 0) (.var 1)
    have hp : PiDefinable n (fun w : Fin 2 → M ↦
        FOHolds φ (Fin.snoc (fun j ↦ f j ![w 0]) (w 1))) := by
      refine ((PiDefinable.of_formula φ hφ).comp fs hfs).congr fun w ↦ ?_
      have hv : (fun j ↦ fs j w) = Fin.snoc (fun j ↦ f j ![w 0]) (w 1) := by
        ext j
        cases j using Fin.lastCases <;> simp [fs]
      rw [hv]
    obtain ⟨K, c, hc⟩ := hp.exists_partial_coded_witnesses hM a
    have hg : Delta0Function (fun w : Fin 1 → M ↦ seqAt K c (w 0)) :=
      Delta0Function.seq hI0 (.const K) (.const c) (.var 0)
    refine ⟨ofDefinable a U hI0 hg, (hasLos_snoc a U hI0 ih f hf hg).mpr ?_⟩
    exact he.mono fun i hi ↦ hc i.1 i.2 hi

theorem hasLos_hierarchy (n : ℕ) (hM : ModelsFirstOrderISigma n M) :
    (∀ {m : ℕ} {φ : FOFormula m}, φ.IsSigma n → HasLos a U hI0 φ) ∧
    (∀ {m : ℕ} {φ : FOFormula m}, φ.IsPi n → HasLos a U hI0 φ) := by
  induction n with
  | zero => exact ⟨fun hφ ↦ hasLos_delta0 a U hI0 hφ,
      fun hφ ↦ hasLos_delta0 a U hI0 hφ⟩
  | succ n ih =>
    have hprev := ih (hM.mono (Nat.le_succ n))
    have hsigma : ∀ {m : ℕ} {φ : FOFormula m},
        φ.IsSigma (n + 1) → HasLos a U hI0 φ := by
      intro m φ hφ
      obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
      have heθ := hasLos_ex_pi a U hI0 hM hθ (hprev.2 hθ)
      intro f hf
      refine (hθiff (Carrier a U hI0) (modelsISigma_zero a U hI0) _ _).trans ?_
      have heθ' := heθ f hf
      simp only [FOHolds, L2Formula.holds_ex] at heθ'
      refine heθ'.trans ?_
      exact Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦
        (hθiff M hI0 _ _).symm)
    refine ⟨hsigma, ?_⟩
    intro m φ hφ
    obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isSigma_iff_not_of_isPi hφ
    intro f hf
    have hn := not_congr (hsigma hψ f hf)
    have hn' := hn.trans (Ultrafilter.eventually_not (f := U)).symm
    have hleft : (¬ FOHolds ψ (fun j ↦ ofDefinable a U hI0 (hf j))) ↔
        FOHolds φ (fun j ↦ ofDefinable a U hI0 (hf j)) := by
      rw [FOHolds, hψiff]
      exact not_not
    refine hleft.symm.trans (hn'.trans ?_)
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ by
      rw [FOHolds, hψiff]
      exact not_not)

theorem hasLos_sigma {n m : ℕ} (hM : ModelsFirstOrderISigma n M)
    {φ : FOFormula m} (hφ : φ.IsSigma n) : HasLos a U hI0 φ :=
  (hasLos_hierarchy a U hI0 n hM).1 hφ

theorem hasLos_pi {n m : ℕ} (hM : ModelsFirstOrderISigma n M)
    {φ : FOFormula m} (hφ : φ.IsPi n) : HasLos a U hI0 φ :=
  (hasLos_hierarchy a U hI0 n hM).2 hφ

theorem modelsFirstOrderISigma {n : ℕ} (hM : ModelsFirstOrderISigma n M) :
    ModelsFirstOrderISigma n (Carrier a U hI0) :=
  modelsFirstOrderISigma_of_los a U hI0 hM (hasLos_sigma a U hI0 hM)

theorem embed_isSigmaElementary {n : ℕ} (hM : ModelsFirstOrderISigma n M) :
    IsSigmaElementary (n + 1) (embed a U hI0) := by
  intro m φ hφ v
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  refine (hθiff M hI0 v (emptySetAssignment M)).trans
    (Iff.trans ?_ (hθiff (Carrier a U hI0) (modelsISigma_zero a U hI0)
      (embed a U hI0 ∘ v) (emptySetAssignment _)).symm)
  have ht := hasLos_pi a U hI0 hM hθ
  let f : Fin m → (Fin 1 → M) → M := fun j _ ↦ v j
  have hf : ∀ j, Delta0Function (f j) := fun j ↦ .const (v j)
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨embed a U hI0 x, ?_⟩
    exact (hasLos_snoc a U hI0 ht f hf (.const x)).mpr
      (Filter.Eventually.of_forall fun _ ↦ hx)
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg, rfl⟩ := exists_definable_representative a U hI0 x
    have he := (hasLos_snoc a U hI0 ht f hf hg).mp hx
    obtain ⟨i, hi⟩ := he.exists
    exact ⟨g ![i.1], hi⟩

theorem los_pi_rows {n m : ℕ} (hM : ModelsFirstOrderISigma n M)
    {φ : FOFormula m} (hφ : φ.IsPi n) (K c : Fin m → M) :
    FOHolds φ (fun j ↦ ofRow a U hI0 (K j) (c j)) ↔
      ∀ᶠ i in (U : Filter {i : M // i < a}),
        FOHolds φ (fun j ↦ seqAt (K j) (c j) i.1) :=
  hasLos_pi a U hI0 hM hφ (fun j w ↦ seqAt (K j) (c j) (w 0))
    (fun j ↦ Delta0Function.seq hI0 (.const (K j)) (.const (c j)) (.var 0))

end CodedUltrapower

end Pigeonhole_Principle
