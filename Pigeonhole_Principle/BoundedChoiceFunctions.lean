module

public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle.Delta0Definable

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_bounded_choice_function {P : (Fin 2 → M) → Prop}
    (hP : Delta0Definable P) (hI0 : ModelsISigma 0 M ∅) (k : M)
    (hex : ∀ x, ∃ y < k, P ![x, y]) :
    ∃ f : M → M, Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) ∧
      ∀ x, f x < k ∧ P ![x, f x] := by
  classical
  let Q : (Fin 2 → M) → Prop := fun v ↦ v 1 < k ∧ P v
  have hQ : Delta0Definable Q := ((Delta0Function.var 1).lt (.const k)).and hP
  have hmin (x : M) : ∃ y, Q ![x, y] ∧ ∀ z < y, ¬ Q ![x, z] := by
    have hq : Delta0Definable (fun v : Fin 1 → M ↦ Q ![x, v 0]) :=
      (hQ.comp ![fun _ : Fin 1 → M ↦ x, fun v ↦ v 0]
        (by intro j; fin_cases j; exact .const x; exact .var 0)).congr (fun v ↦ by
          apply iff_of_eq
          have he : (fun i ↦ ![fun _ : Fin 1 → M ↦ x, fun v ↦ v 0] i v) =
              ![x, v 0] := by funext j; fin_cases j <;> rfl
          exact congrArg Q he)
    exact hq.exists_least hI0 (hex x)
  choose f hf using hmin
  have hbefore : Delta0Definable (fun v : Fin 2 → M ↦ ∀ z < v 1, ¬ Q ![v 0, z]) := by
    have hq : Delta0Definable (fun v : Fin 3 → M ↦ ¬ Q ![v 0, v 2]) :=
      (hQ.comp ![fun v : Fin 3 → M ↦ v 0, fun v ↦ v 2]
        (by intro j; fin_cases j; exact .var 0; exact .var 2)).not.congr (fun v ↦ by
          apply not_congr
          apply iff_of_eq
          have he : (fun i ↦ ![fun v : Fin 3 → M ↦ v 0, fun v ↦ v 2] i v) =
              ![v 0, v 2] := by funext j; fin_cases j <;> rfl
          exact congrArg Q he)
    exact (hq.bounded_all (TermDefinable.var 1)).congr (fun _ ↦ Iff.rfl)
  have hgraph : Delta0Definable (fun v : Fin 2 → M ↦ f (v 0) = v 1) := by
    refine (hQ.and hbefore).congr fun v ↦ ?_
    have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
    have hQv : Q v ↔ Q ![v 0, v 1] := iff_of_eq (congrArg Q hv)
    constructor
    · rintro ⟨hv, hleast⟩
      rcases lt_trichotomy (f (v 0)) (v 1) with hlt | heq | hgt
      · exact (hleast _ hlt (hf (v 0)).1).elim
      · exact heq
      · exact ((hf (v 0)).2 _ hgt (hQv.mp hv)).elim
    · intro heq
      refine ⟨hQv.mpr ?_, ?_⟩
      · rw [← heq]
        exact (hf (v 0)).1
      · rw [← heq]
        exact (hf (v 0)).2
  exact ⟨f, ⟨hgraph, fun _ ↦ k, .const k, fun v ↦ (hf (v 0)).1.1⟩,
    fun x ↦ (hf x).1⟩

end Pigeonhole_Principle.Delta0Definable
