module

public import Pigeonhole_Principle.PairColor

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem mUnpair1_le (hI0 : ModelsISigma 0 M ∅) (p : M) : mUnpair1 p ≤ p := by
  calc
    mUnpair1 p ≤ mPair (mUnpair1 p) (mUnpair2 p) := le_mPair_left hI0 _ _
    _ = p := mPair_mUnpair hI0 p

theorem mUnpair2_le (hI0 : ModelsISigma 0 M ∅) (p : M) : mUnpair2 p ≤ p := by
  calc
    mUnpair2 p ≤ mPair (mUnpair1 p) (mUnpair2 p) := le_mPair_right hI0 _ _
    _ = p := mPair_mUnpair hI0 p

namespace Delta0Function

theorem unpair1 (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 1 → M ↦ mUnpair1 (v 0)) := by
  have hrel : Delta0Definable (fun v : Fin 3 → M ↦ ExpArith.mPair (v 1) (v 2) = v 0) :=
    (pair hI0 (var 1) (var 2)).eq (var 0)
  have hex := hrel.bounded_ex ((TermDefinable.var 0).add (TermDefinable.const 1))
  refine ⟨hex.congr (fun v ↦ ?_), fun v ↦ v 0 + 1,
    (TermDefinable.var 0).add (TermDefinable.const 1), fun v ↦
      lt_of_le_of_lt (mUnpair1_le hI0 _) (ExpArith.lt_add_one _)⟩
  change (∃ y < v 0 + 1, ExpArith.mPair (v 1) y = v 0) ↔ mUnpair1 (v 0) = v 1
  constructor
  · rintro ⟨y, _, heq⟩
    rw [← heq, mUnpair1_mPair hI0]
  · intro heq
    exact ⟨mUnpair2 (v 0), lt_of_le_of_lt (mUnpair2_le hI0 _) (ExpArith.lt_add_one _),
      heq ▸ mPair_mUnpair hI0 (v 0)⟩

theorem unpair2 (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 1 → M ↦ mUnpair2 (v 0)) := by
  have hrel : Delta0Definable (fun v : Fin 3 → M ↦ ExpArith.mPair (v 2) (v 1) = v 0) :=
    (pair hI0 (var 2) (var 1)).eq (var 0)
  have hex := hrel.bounded_ex ((TermDefinable.var 0).add (TermDefinable.const 1))
  refine ⟨hex.congr (fun v ↦ ?_), fun v ↦ v 0 + 1,
    (TermDefinable.var 0).add (TermDefinable.const 1), fun v ↦
      lt_of_le_of_lt (mUnpair2_le hI0 _) (ExpArith.lt_add_one _)⟩
  change (∃ x < v 0 + 1, ExpArith.mPair x (v 1) = v 0) ↔ mUnpair2 (v 0) = v 1
  constructor
  · rintro ⟨x, _, heq⟩
    rw [← heq, mUnpair2_mPair hI0]
  · intro heq
    exact ⟨mUnpair1 (v 0), lt_of_le_of_lt (mUnpair1_le hI0 _) (ExpArith.lt_add_one _),
      heq ▸ mPair_mUnpair hI0 (v 0)⟩

theorem unpairLeft (hI0 : ModelsISigma 0 M ∅) {p : ℕ} {f : (Fin p → M) → M}
    (hf : Delta0Function f) : Delta0Function (fun v ↦ mUnpair1 (f v)) := by
  exact ((unpair1 hI0).comp ![f] (by intro i; fin_cases i; exact hf)).congr
    (fun _ ↦ rfl)

theorem unpairRight (hI0 : ModelsISigma 0 M ∅) {p : ℕ} {f : (Fin p → M) → M}
    (hf : Delta0Function f) : Delta0Function (fun v ↦ mUnpair2 (f v)) := by
  exact ((unpair2 hI0).comp ![f] (by intro i; fin_cases i; exact hf)).congr
    (fun _ ↦ rfl)

end Delta0Function

end Pigeonhole_Principle
