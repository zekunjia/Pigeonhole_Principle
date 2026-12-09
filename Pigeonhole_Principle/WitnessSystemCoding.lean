module

public import Pigeonhole_Principle.WitnessSystems
public import Pigeonhole_Principle.ArithDefinability
public import Pigeonhole_Principle.CardinalPartitions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem pi_relation (S : WitnessSystem n M) :
    PiDefinable n (fun w : Fin 2 → M ↦ S.Rel (w 0) (w 1)) := by
  refine (PiDefinable.of_formula_params S.formula S.isPi S.values).congr fun w ↦ ?_
  have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hw, append_two]
  rfl

theorem exists_of_pi {R : M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) (hA : A < exp2 B) :
    ∃ S : WitnessSystem n M, S.bound = B ∧ S.code = A ∧
      ∀ x z, S.Rel x z ↔ R x z := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hR
  refine ⟨⟨p, φ, hφ, v, B, A, hA⟩, rfl, rfl, fun x z ↦ ?_⟩
  simpa [Rel, ← append_two] using heq ![x, z]

noncomputable def fromPredicate {R : M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) (hA : A < exp2 B) : WitnessSystem n M :=
  Classical.choose (exists_of_pi hR B A hA)

theorem fromPredicate_bound {R : M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) (hA : A < exp2 B) :
    (fromPredicate hR B A hA).bound = B :=
  (Classical.choose_spec (exists_of_pi hR B A hA)).1

theorem fromPredicate_code {R : M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) (hA : A < exp2 B) :
    (fromPredicate hR B A hA).code = A :=
  (Classical.choose_spec (exists_of_pi hR B A hA)).2.1

theorem rel_fromPredicate {R : M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) (hA : A < exp2 B) (x z : M) :
    (fromPredicate hR B A hA).Rel x z ↔ R x z :=
  (Classical.choose_spec (exists_of_pi hR B A hA)).2.2 x z

theorem stage_remaining_card (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) {W D E : M}
    (hD : S.IsStage W D) (hE : S.IsRemaining W E) :
    cardMask S.bound D + cardMask S.bound E = cardMask S.bound S.code := by
  apply cardMask_partition hI0
  intro x hx
  have hd := hD.2 x hx
  have he := hE.2 x hx
  rcases bitM_eq_zero_or_one hI0 S.code x with hA | hA <;>
    rcases bitM_eq_zero_or_one hI0 D x with hd0 | hd0 <;>
    rcases bitM_eq_zero_or_one hI0 E x with he0 | he0 <;>
    simp_all

theorem stage_bound_of_not_unitHalf (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (hnot : ¬ S.UnitHalf) {W D E : M}
    (hD : S.IsStage W D) (hE : S.IsRemaining W E) :
    cardMask S.bound D ≤ divM (cardMask S.bound S.code) 2 := by
  apply le_divM_two_of_two_mul_le hI0
  apply two_mul_left_le_of_partition (S.stage_remaining_card hI0 hD hE)
  exact le_of_not_gt (fun h ↦ hnot ⟨W, E, hE, h⟩)

end WitnessSystem

end Pigeonhole_Principle
