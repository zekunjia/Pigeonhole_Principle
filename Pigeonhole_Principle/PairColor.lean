module

public import Pigeonhole_Principle.FunctionClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem mPair_le_polynomial (hI0 : ModelsISigma 0 M ∅) (x y : M) :
    mPair x y ≤ (x + y) * (x + y + 1) + 2 * y := by
  have h := (mPair_eq_iff hI0 (x := x) (y := y) (p := mPair x y)).mp rfl
  calc
    mPair x y = 1 * mPair x y := (one_mul _).symm
    _ ≤ 2 * mPair x y := mul_le_mul_of_nonneg_right one_le_two zero_le
    _ = (x + y) * (x + y + 1) + 2 * y := h.symm

namespace Delta0Function

theorem mPair (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 2 → M ↦ ExpArith.mPair (v 0) (v 1)) := by
  have hg : Delta0Definable (fun v : Fin 3 → M ↦ ExpArith.mPair (v 0) (v 1) = v 2) := by
    exact (Delta0Definable.of_formula
      (mPairEqFormula (.var 0) (.var 1) (.var 2))
      (isSigma0_mPairEqFormula _ _ _)).congr (fun v ↦ by
        simp only [holds_mPairEqFormula_iff hI0, L2Term.eval_var])
  let t : L2Term 2 :=
    .add (.add (.mul (.add (.var 0) (.var 1))
      (.add (.add (.var 0) (.var 1)) .one))
      (.mul (.add .one .one) (.var 1))) .one
  refine ⟨hg, fun v ↦ (v 0 + v 1) * (v 0 + v 1 + 1) + 2 * v 1 + 1, ?_, ?_⟩
  · exact (TermDefinable.of_term t).congr (fun _ ↦ by simp [t, one_add_one_eq_two])
  · intro v
    exact lt_of_le_of_lt (mPair_le_polynomial hI0 _ _) (ExpArith.lt_add_one _)

theorem pair {n : ℕ} (hI0 : ModelsISigma 0 M ∅) {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ ExpArith.mPair (f v) (g v)) :=
  ((mPair hI0).comp ![f, g] (by intro i; fin_cases i <;> assumption)).congr
    (fun _ ↦ rfl)

theorem bit {n : ℕ} (hI0 : ModelsISigma 0 M ∅) {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ ExpArith.bitM (f v) (g v)) :=
  ((bitM hI0).comp ![f, g] (by intro i; fin_cases i <;> assumption)).congr
    (fun _ ↦ rfl)

theorem card {n : ℕ} (hI0 : ModelsISigma 0 M ∅) {f g : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ ExpArith.cardMask (f v) (g v)) :=
  ((cardMask hI0).comp ![f, g] (by intro i; fin_cases i <;> assumption)).congr
    (fun _ ↦ rfl)

end Delta0Function

noncomputable def pairColor (C x y : M) : M := bitM C (mPair x y)

def MaskSubset (B H A : M) : Prop :=
  ∀ x < B, bitM H x = 1 → bitM A x = 1

def PairHomogeneous (B H C i : M) : Prop :=
  ∀ x < B, ∀ y < B, bitM H x = 1 → bitM H y = 1 → x < y → pairColor C x y = i

def HasHomogeneousMask (B C A a i : M) : Prop :=
  ∃ H < exp2 B, cardMask B H = a ∧ MaskSubset B H A ∧ PairHomogeneous B H C i

def PairRamseyPredicate (B C a₀ a₁ t : M) : Prop :=
  ∀ u ≤ a₀, ∀ v ≤ a₁, u + v ≤ t →
    ∀ A < exp2 B, exp2 (2 * (u + v)) ≤ cardMask B A →
      HasHomogeneousMask B C A u 0 ∨ HasHomogeneousMask B C A v 1

theorem pairColor_le_one (hI0 : ModelsISigma 0 M ∅) (C x y : M) :
    pairColor C x y ≤ 1 := bitM_le_one hI0 _ _

theorem pairColor_zero_or_one (hI0 : ModelsISigma 0 M ∅) (C x y : M) :
    pairColor C x y = 0 ∨ pairColor C x y = 1 := bitM_eq_zero_or_one hI0 _ _

theorem pairColor_eq_zero_or_one (hI0 : ModelsISigma 0 M ∅) (C x y : M) :
    pairColor C x y = 0 ∨ pairColor C x y = 1 :=
  pairColor_zero_or_one hI0 C x y

theorem pairColor_delta0Function (hI0 : ModelsISigma 0 M ∅) (C : M) :
    Delta0Function (fun w : Fin 2 → M ↦ pairColor C (w 0) (w 1)) :=
  Delta0Function.bit hI0 (.const C)
    (Delta0Function.pair hI0 (.var 0) (.var 1))

theorem pairColor_row_delta0Function (hI0 : ModelsISigma 0 M ∅) (C p : M) :
    Delta0Function (fun w : Fin 1 → M ↦ pairColor C p (w 0)) :=
  Delta0Function.bit hI0 (.const C)
    (Delta0Function.pair hI0 (.const p) (.var 0))

theorem delta0_maskSubset (hI0 : ModelsISigma 0 M ∅) (B : M) :
    Delta0Definable (fun w : Fin 2 → M ↦ MaskSubset B (w 0) (w 1)) := by
  have hH : Delta0Definable (fun w : Fin 3 → M ↦ bitM (w 0) (w 2) = 1) :=
    (Delta0Function.bit hI0 (.var 0) (.var 2)).eq (.const 1)
  have hA : Delta0Definable (fun w : Fin 3 → M ↦ bitM (w 1) (w 2) = 1) :=
    (Delta0Function.bit hI0 (.var 1) (.var 2)).eq (.const 1)
  exact ((hH.imp hA).bounded_all (TermDefinable.const B)).congr (fun _ ↦ Iff.rfl)

theorem delta0_pairHomogeneous (hI0 : ModelsISigma 0 M ∅) (B C : M) :
    Delta0Definable (fun w : Fin 2 → M ↦ PairHomogeneous B (w 0) C (w 1)) := by
  have hx : Delta0Definable (fun w : Fin 4 → M ↦ bitM (w 0) (w 2) = 1) :=
    (Delta0Function.bit hI0 (.var 0) (.var 2)).eq (.const 1)
  have hy : Delta0Definable (fun w : Fin 4 → M ↦ bitM (w 0) (w 3) = 1) :=
    (Delta0Function.bit hI0 (.var 0) (.var 3)).eq (.const 1)
  have hlt : Delta0Definable (fun w : Fin 4 → M ↦ w 2 < w 3) :=
    Delta0Function.lt (.var 2) (.var 3)
  have hcol : Delta0Definable (fun w : Fin 4 → M ↦ pairColor C (w 2) (w 3) = w 1) :=
    (Delta0Function.bit hI0 (.const C) (Delta0Function.pair hI0 (.var 2) (.var 3))).eq (.var 1)
  exact ((((hx.imp (hy.imp (hlt.imp hcol))).bounded_all (TermDefinable.const B)).bounded_all
    (TermDefinable.const B))).congr (fun _ ↦ Iff.rfl)

theorem delta0_hasHomogeneousMask (hI0 : ModelsISigma 0 M ∅) (B C : M) :
    Delta0Definable (fun w : Fin 3 → M ↦ HasHomogeneousMask B C (w 0) (w 1) (w 2)) := by
  have hcard : Delta0Definable (fun w : Fin 4 → M ↦ cardMask B (w 3) = w 1) :=
    (Delta0Function.card hI0 (.const B) (.var 3)).eq (.var 1)
  have hsub : Delta0Definable (fun w : Fin 4 → M ↦ MaskSubset B (w 3) (w 0)) :=
    (delta0_maskSubset hI0 B).reindex ![3, 0]
  have hhom : Delta0Definable (fun w : Fin 4 → M ↦ PairHomogeneous B (w 3) C (w 2)) :=
    (delta0_pairHomogeneous hI0 B C).reindex ![3, 2]
  exact ((hcard.and (hsub.and hhom)).bounded_ex (TermDefinable.const (exp2 B))).congr
    (fun _ ↦ Iff.rfl)

theorem delta0_pairRamseyPredicate (hI0 : ModelsISigma 0 M ∅) (B C a₀ a₁ : M) :
    Delta0Definable (fun w : Fin 1 → M ↦ PairRamseyPredicate B C a₀ a₁ (w 0)) := by
  have hleft : Delta0Definable (fun w : Fin 4 → M ↦ HasHomogeneousMask B C (w 3) (w 1) 0) :=
    (delta0_hasHomogeneousMask hI0 B C).comp
      ![(fun w : Fin 4 → M ↦ w 3), (fun w ↦ w 1), (fun _ ↦ 0)]
      (by intro i; fin_cases i; exact .var 3; exact .var 1; exact .const 0)
  have hright : Delta0Definable (fun w : Fin 4 → M ↦ HasHomogeneousMask B C (w 3) (w 2) 1) :=
    (delta0_hasHomogeneousMask hI0 B C).comp
      ![(fun w : Fin 4 → M ↦ w 3), (fun w ↦ w 2), (fun _ ↦ 1)]
      (by intro i; fin_cases i; exact .var 3; exact .var 2; exact .const 1)
  have hsize : Delta0Definable (fun w : Fin 4 → M ↦
      exp2 (2 * (w 1 + w 2)) ≤ cardMask B (w 3)) :=
    ((Delta0Function.const 2).mul ((Delta0Function.var 1).add (.var 2))).exp2.le
      (Delta0Function.card hI0 (.const B) (.var 3))
  have hA := (hsize.imp (hleft.or hright)).bounded_all (TermDefinable.const (exp2 B))
  have hsum : Delta0Definable (fun w : Fin 3 → M ↦ w 1 + w 2 ≤ w 0) :=
    ((Delta0Function.var 1).add (.var 2)).le (.var 0)
  have h := (((hsum.imp hA).bounded_all (TermDefinable.const (a₁ + 1))).bounded_all
    (TermDefinable.const (a₀ + 1)))
  exact h.congr (fun w ↦ by
    change (∀ u < a₀ + 1, ∀ v < a₁ + 1, u + v ≤ w 0 →
      ∀ A < exp2 B, exp2 (2 * (u + v)) ≤ cardMask B A →
        HasHomogeneousMask B C A u 0 ∨ HasHomogeneousMask B C A v 1) ↔ _
    simp only [PairRamseyPredicate, lt_add_one_iff])

end Pigeonhole_Principle
