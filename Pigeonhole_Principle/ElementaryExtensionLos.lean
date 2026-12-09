module

public import Pigeonhole_Principle.ElementaryExtensionArithmetic
public import Pigeonhole_Principle.FirstOrderElementary

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle.ElementaryExtension

universe u

variable {M : Type u} [ExpArith M] (U : Ultrafilter M)

def HasLos {m : ℕ} (φ : FOFormula m) : Prop :=
  ∀ f : Fin m → Representative M,
    FOHolds φ (fun j ↦ ofRep U (f j)) ↔
      ∀ᶠ i in (U : Filter M), FOHolds φ (fun j ↦ (f j).eval i)

theorem hasLos_not {m : ℕ} {φ : FOFormula m} (hφ : HasLos U φ) :
    HasLos U φ.not := by
  intro f
  simp only [FOHolds, L2Formula.holds_not]
  exact (not_congr (hφ f)).trans (Ultrafilter.eventually_not (f := U)).symm

theorem hasLos_imp {m : ℕ} {φ ψ : FOFormula m}
    (hφ : HasLos U φ) (hψ : HasLos U ψ) : HasLos U (.imp φ ψ) := by
  intro f
  simp only [FOHolds, L2Formula.holds_imp]
  exact (imp_congr (hφ f) (hψ f)).trans (Ultrafilter.eventually_imp (f := U)).symm

theorem hasLos_snoc {m : ℕ} {φ : FOFormula (m + 1)} (hφ : HasLos U φ)
    (f : Fin m → Representative M) (r : Representative M) :
    FOHolds φ (Fin.snoc (fun j ↦ ofRep U (f j)) (ofRep U r)) ↔
      ∀ᶠ i in (U : Filter M),
        FOHolds φ (Fin.snoc (fun j ↦ (f j).eval i) (r.eval i)) := by
  have ht : (fun j : Fin (m + 1) ↦
      ofRep U (Fin.snoc (α := fun _ ↦ Representative M) f r j)) =
      Fin.snoc (fun j ↦ ofRep U (f j)) (ofRep U r) := by
    ext j
    cases j using Fin.lastCases <;> simp
  have hs (i : M) : (fun j : Fin (m + 1) ↦
      (Fin.snoc (α := fun _ ↦ Representative M) f r j).eval i) =
      Fin.snoc (fun j ↦ (f j).eval i) (r.eval i) := by
    ext j
    cases j using Fin.lastCases <;> simp
  simpa only [ht, hs] using hφ (Fin.snoc f r)

theorem hasLos_ex {m : ℕ} {φ : FOFormula (m + 1)}
    (hφ : HasLos U φ) : HasLos U φ.ex := by
  intro f
  simp only [FOHolds, L2Formula.holds_ex]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := ofRep_surjective U x
    exact ((hasLos_snoc U hφ f r).mp hx).mono fun i hi ↦ ⟨r.eval i, hi⟩
  · intro h
    let r := Representative.witness φ f
    refine ⟨ofRep U r, (hasLos_snoc U hφ f r).mpr ?_⟩
    exact h.mono fun i hi ↦ Representative.eval_witness_spec φ f i hi

theorem hasLos_all {m : ℕ} {φ : FOFormula (m + 1)}
    (hφ : HasLos U φ) : HasLos U φ.all := by
  have h := hasLos_not U (hasLos_ex U (hasLos_not U hφ))
  intro f
  simpa only [FOHolds, L2Formula.holds_not, L2Formula.holds_ex,
    L2Formula.holds_all, not_exists, not_not] using h f

theorem hasLos {m : ℕ} (φ : FOFormula m) : HasLos U φ := by
  cases φ with
  | falsum =>
    intro f
    constructor
    · exact False.elim
    · intro h
      obtain ⟨i, hi⟩ := h.exists
      exact hi
  | eq s t =>
    intro f
    simp only [FOHolds, L2Formula.holds_eq, ← ofRep_termRepresentative U]
    exact (ofRep_eq_iff U _ _).trans
      (Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ by
        rw [eval_termRepresentative, eval_termRepresentative]))
  | le s t =>
    intro f
    simp only [FOHolds, L2Formula.holds_le, ← ofRep_termRepresentative U]
    exact (ofRep_le_iff U _ _).trans
      (Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ by
        rw [eval_termRepresentative, eval_termRepresentative]))
  | mem j _ => exact j.elim0
  | imp φ ψ => exact hasLos_imp U (hasLos φ) (hasLos ψ)
  | all φ => exact hasLos_all U (hasLos φ)
termination_by sizeOf φ

theorem exists_representatives {m : ℕ} (v : Fin m → Carrier U) :
    ∃ f : Fin m → Representative M, (fun j ↦ ofRep U (f j)) = v := by
  choose f hf using fun j ↦ ofRep_surjective U (v j)
  exact ⟨f, funext hf⟩

theorem all_valuations_transfer {m : ℕ} (φ : FOFormula m)
    (h : ∀ v : Fin m → M, FOHolds φ v) :
    ∀ v : Fin m → Carrier U, FOHolds φ v := by
  intro v
  obtain ⟨f, rfl⟩ := exists_representatives U v
  exact (hasLos U φ f).mpr (Filter.Eventually.of_forall fun i ↦ h _)

theorem embed_elementary : IsFirstOrderElementary (embed U) := by
  intro m φ v
  have h := hasLos U φ (fun j ↦ Representative.constant (v j))
  have hv : (fun j ↦ ofRep U (Representative.constant (v j))) = embed U ∘ v := rfl
  rw [hv] at h
  have hs (i : M) : (fun j ↦ (Representative.constant (v j)).eval i) = v := rfl
  simp only [hs] at h
  have hevent : (∀ᶠ _i in (U : Filter M), FOHolds φ v) ↔ FOHolds φ v :=
    ⟨fun he ↦ he.exists.choose_spec, fun hv ↦ Filter.Eventually.of_forall fun _ ↦ hv⟩
  exact hevent.symm.trans h.symm

end Pigeonhole_Principle.ElementaryExtension
