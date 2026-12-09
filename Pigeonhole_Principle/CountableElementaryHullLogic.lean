module

public import Pigeonhole_Principle.CountableElementaryHull
public import Pigeonhole_Principle.FirstOrderElementary
public import Pigeonhole_Principle.ElementaryExtensionTheory

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace CountableElementaryHull

variable {M : Type u} [ExpArith M] (a : M)

def Absolute {m : ℕ} (φ : FOFormula m) : Prop :=
  ∀ v : Fin m → Carrier a, FOHolds φ v ↔ FOHolds φ (val a ∘ v)

theorem absolute_not {m : ℕ} {φ : FOFormula m} (hφ : Absolute a φ) :
    Absolute a φ.not := by
  intro v
  exact not_congr (hφ v)

theorem absolute_imp {m : ℕ} {φ ψ : FOFormula m}
    (hφ : Absolute a φ) (hψ : Absolute a ψ) : Absolute a (.imp φ ψ) := by
  intro v
  exact imp_congr (hφ v) (hψ v)

theorem absolute_ex {m : ℕ} {φ : FOFormula (m + 1)} (hφ : Absolute a φ) :
    Absolute a φ.ex := by
  intro v
  simp only [FOHolds, L2Formula.holds_ex]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨val a x, ?_⟩
    simpa only [Fin.comp_snoc] using (hφ (Fin.snoc v x)).mp hx
  · intro h
    obtain ⟨x, hx⟩ := witness a φ v h
    refine ⟨x, (hφ (Fin.snoc v x)).mpr ?_⟩
    simpa only [Fin.comp_snoc] using hx

theorem absolute_all {m : ℕ} {φ : FOFormula (m + 1)} (hφ : Absolute a φ) :
    Absolute a φ.all := by
  have h := absolute_not a (absolute_ex a (absolute_not a hφ))
  intro v
  simpa only [FOHolds, L2Formula.holds_not, L2Formula.holds_ex,
    L2Formula.holds_all, not_exists, not_not] using h v

theorem absolute {m : ℕ} (φ : FOFormula m) : Absolute a φ := by
  cases φ with
  | falsum => intro v; rfl
  | eq s t =>
    intro v
    simp only [FOHolds, L2Formula.holds_eq, ← eval_val]
    exact (val_injective a).eq_iff.symm
  | le s t =>
    intro v
    simp only [FOHolds, L2Formula.holds_le, ← eval_val]
    rfl
  | mem j _ => exact j.elim0
  | imp φ ψ => exact absolute_imp a (absolute φ) (absolute ψ)
  | all φ => exact absolute_all a (absolute φ)
termination_by sizeOf φ

theorem val_elementary : IsFirstOrderElementary (val a) := absolute a

theorem modelsFirstOrderISigma {n : ℕ} (hM : ModelsFirstOrderISigma n M) :
    ModelsFirstOrderISigma n (Carrier a) := by
  intro m φ hφ v hzero hsucc x
  have hm : FOHolds (inductionInstance φ) (val a ∘ v) :=
    (holds_inductionInstance_iff φ _).mpr (hM φ hφ _)
  have hh := (val_elementary a (inductionInstance φ) v).mpr hm
  exact (holds_inductionInstance_iff φ v).mp hh hzero hsucc x

end CountableElementaryHull

theorem exists_countable_elementary_submodel
    {M : Type u} [ExpArith M] (a : M) :
    ∃ (N : Type u) (arith : ExpArith N),
      let _ := arith
      ∃ (e : N → M), IsFirstOrderElementary e ∧ Countable N ∧
        ∃ b : N, e b = a := by
  let N := CountableElementaryHull.Carrier a
  let e : N → M := CountableElementaryHull.val a
  exact ⟨N, inferInstance, e, CountableElementaryHull.val_elementary a,
    inferInstance, CountableElementaryHull.parameter a, rfl⟩

end Pigeonhole_Principle
