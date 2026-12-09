module

public import Pigeonhole_Principle.CodedUltrapowerSelection

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace Delta0Function

theorem onVar {q : ℕ} {f : (Fin 1 → M) → M}
    (hf : Delta0Function f) (j : Fin q) :
    Delta0Function (fun v : Fin q → M ↦ f ![v j]) := by
  refine (hf.reindex (fun _ ↦ j)).congr fun v ↦ ?_
  congr 1
  ext i
  fin_cases i
  rfl

end Delta0Function

namespace CodedUltrapower

variable (a : M) (U : Ultrafilter {i : M // i < a}) (hI0 : ModelsISigma 0 M ∅)

def HasLos {m : ℕ} (φ : FOFormula m) : Prop :=
  ∀ (f : Fin m → (Fin 1 → M) → M) (hf : ∀ j, Delta0Function (f j)),
    FOHolds φ (fun j ↦ ofDefinable a U hI0 (hf j)) ↔
      ∀ᶠ i in (U : Filter {i : M // i < a}), FOHolds φ (fun j ↦ f j ![i.1])

theorem hasLos_not {m : ℕ} {φ : FOFormula m} (hφ : HasLos a U hI0 φ) :
    HasLos a U hI0 φ.not := by
  intro f hf
  simp only [FOHolds, L2Formula.holds_not]
  exact (not_congr (hφ f hf)).trans (Ultrafilter.eventually_not (f := U)).symm

theorem hasLos_imp {m : ℕ} {φ ψ : FOFormula m}
    (hφ : HasLos a U hI0 φ) (hψ : HasLos a U hI0 ψ) :
    HasLos a U hI0 (.imp φ ψ) := by
  intro f hf
  simp only [FOHolds, L2Formula.holds_imp]
  exact (imp_congr (hφ f hf) (hψ f hf)).trans (Ultrafilter.eventually_imp (f := U)).symm

theorem hasLos_snoc {m : ℕ} {φ : FOFormula (m + 1)} (hφ : HasLos a U hI0 φ)
    (f : Fin m → (Fin 1 → M) → M) (hf : ∀ j, Delta0Function (f j))
    {g : (Fin 1 → M) → M} (hg : Delta0Function g) :
    FOHolds φ (Fin.snoc (fun j ↦ ofDefinable a U hI0 (hf j))
      (ofDefinable a U hI0 hg)) ↔
      ∀ᶠ i in (U : Filter {i : M // i < a}),
        FOHolds φ (Fin.snoc (fun j ↦ f j ![i.1]) (g ![i.1])) := by
  rw [snoc_ofDefinable]
  exact (hφ _ (Delta0Function.snocFamily hf hg)).trans
    (Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ by
      rw [snoc_eval_function]))

theorem hasLos_boundedEx {m : ℕ} (b : L2Term m) {φ : FOFormula (m + 1)}
    (hφ : φ.IsSigma0) (ih : HasLos a U hI0 φ) :
    HasLos a U hI0 (.bdExLe b φ) := by
  intro f hf
  simp only [FOHolds, L2Formula.holds_bdExLe]
  let f₂ : Fin m → (Fin 2 → M) → M := fun j w ↦ f j ![w 0]
  have hf₂ : ∀ j, Delta0Function (f₂ j) := fun j ↦ (hf j).onVar 0
  let fs : Fin (m + 1) → (Fin 2 → M) → M :=
    Fin.snoc f₂ (fun w ↦ w 1)
  have hfs : ∀ j, Delta0Function (fs j) :=
    Delta0Function.snocFamily hf₂ (.var 1)
  have hp : Delta0Definable (fun w : Fin 2 → M ↦
      FOHolds φ (Fin.snoc (fun j ↦ f j ![w 0]) (w 1))) := by
    refine ((Delta0Definable.of_formula φ hφ).comp fs hfs).congr fun w ↦ ?_
    have he : (fun j ↦ fs j w) = Fin.snoc (fun j ↦ f j ![w 0]) (w 1) := by
      ext j
      cases j using Fin.lastCases <;> simp [fs, f₂]
    rw [he]
    rfl
  have hR : Delta0Definable (fun w : Fin 2 → M ↦
      w 1 ≤ b.eval (fun j ↦ f j ![w 0]) ∧
        FOHolds φ (Fin.snoc (fun j ↦ f j ![w 0]) (w 1))) :=
    ((Delta0Function.var 1).le (Delta0Function.termEval b f₂ hf₂)).and hp
  constructor
  · rintro ⟨x, hx, hpx⟩
    obtain ⟨g, hg, rfl⟩ := exists_definable_representative a U hI0 x
    have he₁ : ∀ᶠ i in (U : Filter {i : M // i < a}),
        g ![i.1] ≤ b.eval (fun j ↦ f j ![i.1]) := by
      rw [eval_ofDefinable] at hx
      exact (ofDefinable_le_iff a U hI0 hg _).mp hx
    have he₂ := (hasLos_snoc a U hI0 ih f hf hg).mp hpx
    exact (he₁.and he₂).mono fun i hi ↦ ⟨g ![i.1], hi.1, hi.2⟩
  · intro he
    obtain ⟨K, d, _, hd⟩ := (Delta0Function.termEval b f hf).exists_interval_code hI0 a
    obtain ⟨c, _, hc⟩ := hR.exists_partial_bounded_witnesses hI0 a K
    let g : (Fin 1 → M) → M := fun w ↦ seqAt K c (w 0)
    have hg : Delta0Function g := Delta0Function.seq hI0 (.const K) (.const c) (.var 0)
    have hes : ∀ᶠ i in (U : Filter {i : M // i < a}),
        g ![i.1] ≤ b.eval (fun j ↦ f j ![i.1]) ∧
          FOHolds φ (Fin.snoc (fun j ↦ f j ![i.1]) (g ![i.1])) := by
      refine he.mono fun i hi ↦ hc i.1 i.2 ?_
      obtain ⟨y, hy, hpy⟩ := hi
      refine ⟨y, lt_of_le_of_lt hy ?_, hy, hpy⟩
      rw [← hd i.1 i.2]
      exact seqAt_lt hI0 K d i.1
    refine ⟨ofDefinable a U hI0 hg, ?_, (hasLos_snoc a U hI0 ih f hf hg).mpr
      (hes.mono fun _ h ↦ h.2)⟩
    rw [eval_ofDefinable]
    exact (ofDefinable_le_iff a U hI0 hg _).mpr (hes.mono fun _ h ↦ h.1)

theorem hasLos_boundedAll {m : ℕ} (b : L2Term m) {φ : FOFormula (m + 1)}
    (hφ : φ.IsSigma0) (ih : HasLos a U hI0 φ) :
    HasLos a U hI0 (.bdAllLe b φ) := by
  intro f hf
  have hex := hasLos_boundedEx a U hI0 b hφ.not (hasLos_not a U hI0 ih) f hf
  have hn := (not_congr hex).trans (Ultrafilter.eventually_not (f := U)).symm
  simpa only [FOHolds, L2Formula.holds_bdExLe, L2Formula.holds_bdAllLe,
    L2Formula.holds_not, not_exists, not_and, not_not] using hn

theorem hasLos_delta0 {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma0) :
    HasLos a U hI0 φ := by
  cases hφ with
  | falsum =>
    intro f hf
    constructor
    · exact False.elim
    · intro h
      obtain ⟨i, hi⟩ := h.exists
      exact hi
  | eq t s =>
    intro f hf
    simp only [FOHolds, L2Formula.holds_eq, eval_ofDefinable]
    exact ofDefinable_eq_iff a U hI0 _ _
  | le t s =>
    intro f hf
    simp only [FOHolds, L2Formula.holds_le, eval_ofDefinable]
    exact ofDefinable_le_iff a U hI0 _ _
  | mem j _ => exact j.elim0
  | imp hφ hψ =>
    exact hasLos_imp a U hI0 (hasLos_delta0 hφ) (hasLos_delta0 hψ)
  | bdAllLe b hφ => exact hasLos_boundedAll a U hI0 b hφ (hasLos_delta0 hφ)
  | bdExLe b hφ => exact hasLos_boundedEx a U hI0 b hφ (hasLos_delta0 hφ)
termination_by sizeOf φ
decreasing_by
  all_goals simp_all only [heq_eq_eq]
  all_goals subst_vars
  all_goals simp [L2Formula.bdAllLe_def, L2Formula.bdExLe_def, L2Formula.not_def]
  all_goals omega

end CodedUltrapower

end Pigeonhole_Principle
