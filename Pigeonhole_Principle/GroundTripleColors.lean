module

public import Pigeonhole_Principle.GroundTripleImages

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

noncomputable def colorValue (χ τ : M) : M := seqAt 2 χ τ

noncomputable def updateColorDigit (E χ R i τ : M) : M := by
  classical
  exact if colorValue χ τ = 0 ∧ bitM R τ = 1 ∧ i < 2 ∧ TripleBelow E τ
    then i + 1 else colorValue χ τ

def IsColoring (E χ : M) : Prop :=
  χ < exp2 (2 * tripleIndexBound E) ∧
    ∀ τ < tripleIndexBound E, colorValue χ τ ≠ 0 →
      TripleBelow E τ ∧ colorValue χ τ < 3

def Extends (E χ χ' : M) : Prop :=
  ∀ τ < tripleIndexBound E, colorValue χ τ ≠ 0 → colorValue χ' τ = colorValue χ τ

def HasColor (χ τ i : M) : Prop := colorValue χ τ = i + 1 ∧ i < 2

theorem Extends.refl (E χ : M) : Extends E χ χ := fun _ _ _ ↦ rfl

theorem Extends.trans {E χ χ' χ'' : M} (h : Extends E χ χ') (h' : Extends E χ' χ'') :
    Extends E χ χ'' := by
  intro τ hτ hn
  have he := h τ hτ hn
  exact (h' τ hτ (he ▸ hn)).trans he

theorem Extends.hasColor {E χ χ' τ i : M} (h : Extends E χ χ')
    (hτ : τ < tripleIndexBound E) (hi : HasColor χ τ i) : HasColor χ' τ i := by
  have hn : colorValue χ τ ≠ 0 := by
    rw [hi.1]
    exact ne_of_gt (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
  exact ⟨(h τ hτ hn).trans hi.1, hi.2⟩

namespace Syntax

noncomputable def updateGuard : UniformBoundedPredicate.{u} 5 :=
  (UniformBoundedPredicate.eq (.seq (.const 2) (.var 1) (.var 4)) (.const 0)).and
    ((UniformBoundedPredicate.eq (.bit (.var 2) (.var 4)) (.const 1)).and
      ((UniformBoundedPredicate.lt (.var 3) (.const 2)).and
        (PairProductSyntax.tripleBelow.comp ![.var 0, .var 4])))

noncomputable def updateDigit : UniformBoundedFunction.{u} 5 :=
  .ite updateGuard ((UniformBoundedFunction.var 3).add (.const 1))
    (.seq (.const 2) (.var 1) (.var 4))

theorem eval_updateGuard (v : Fin 5 → M) :
    updateGuard.{u}.eval v ↔ colorValue (v 1) (v 4) = 0 ∧ bitM (v 2) (v 4) = 1 ∧
      v 3 < 2 ∧ TripleBelow (v 0) (v 4) := by
  simp [updateGuard, colorValue, PairProductSyntax.tripleBelow,
    TripleBelow, tripleFirst, tripleSecond, tripleThird]

end Syntax

theorem exists_uniformColorUpdate : ∃ F : UniformBoundedFunction.{u} 4,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (E χ R i : M),
      F.eval ![E, χ, R, i] < exp2 (2 * tripleIndexBound E) ∧
      ∀ τ < tripleIndexBound E,
        colorValue (F.eval ![E, χ, R, i]) τ = updateColorDigit E χ R i τ := by
  classical
  have hb : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (v : Fin 4 → M) x, x < tripleIndexBound (v 0) →
      Syntax.updateDigit.eval (Fin.snoc v x) < exp2 (2 : M) := by
    intro M _ hI0 v x _hx
    rw [Syntax.updateDigit, UniformBoundedFunction.eval_ite]
    by_cases hp : Syntax.updateGuard.eval (Fin.snoc v x)
    · rw [ite_eq_left hp]
      have hi := ((Syntax.eval_updateGuard _).mp hp).2.2.1
      simp only [UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_var,
        UniformBoundedFunction.eval_const, Nat.cast_one]
      have hi' : v 3 + 1 ≤ 2 := add_one_le_iff.mpr hi
      exact hi'.trans_lt (lt_exp2 2)
    · rw [ite_eq_right hp]
      simp only [UniformBoundedFunction.eval_seq, UniformBoundedFunction.eval_const,
        UniformBoundedFunction.eval_var]
      exact seqAt_lt hI0 _ _ _
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_tabulation Syntax.updateDigit (.const 2)
    (UniformBoundedFunction.tripleBound (.var 0)) (fun hI0 v x hx ↦ by simpa using hb hI0 v x (by simpa using hx))
  refine ⟨F, fun {M} _ hI0 E χ R i ↦ ?_⟩
  obtain ⟨hb, hs⟩ := hF hI0 ![E, χ, R, i]
  refine ⟨by simpa using hb, fun τ hτ ↦ ?_⟩
  have he := hs τ (by simpa using hτ)
  simpa [updateColorDigit, colorValue, Syntax.updateDigit, Syntax.eval_updateGuard] using he

noncomputable def colorUpdateFunction : UniformBoundedFunction.{u} 4 :=
  exists_uniformColorUpdate.choose

noncomputable def updateColor (E χ R i : M) : M := colorUpdateFunction.{u}.eval ![E, χ, R, i]

theorem updateColor_bound (hI0 : ModelsISigma 0 M ∅) (E χ R i : M) :
    updateColor E χ R i < exp2 (2 * tripleIndexBound E) :=
  (exists_uniformColorUpdate.choose_spec hI0 E χ R i).1

theorem updateColor_value (hI0 : ModelsISigma 0 M ∅) (E χ R i τ : M)
    (hτ : τ < tripleIndexBound E) :
    colorValue (updateColor E χ R i) τ = updateColorDigit E χ R i τ :=
  (exists_uniformColorUpdate.choose_spec hI0 E χ R i).2 τ hτ

theorem updateColor_extends (hI0 : ModelsISigma 0 M ∅) (E χ R i : M) :
    Extends E χ (updateColor E χ R i) := by
  intro τ hτ hn
  rw [updateColor_value hI0 E χ R i τ hτ]
  simp [updateColorDigit, hn]

theorem updateColor_isColoring (hI0 : ModelsISigma 0 M ∅) {E χ R i : M}
    (hχ : IsColoring E χ) : IsColoring E (updateColor E χ R i) := by
  refine ⟨updateColor_bound hI0 E χ R i, fun τ hτ hn ↦ ?_⟩
  classical
  rw [updateColor_value hI0 E χ R i τ hτ] at hn ⊢
  simp only [updateColorDigit] at hn ⊢
  split_ifs at hn ⊢ with hp
  · exact ⟨hp.2.2.2, lt_of_le_of_lt (add_one_le_iff.mpr hp.2.2.1) (by norm_num)⟩
  · exact hχ.2 τ hτ hn

end Pigeonhole_Principle.GroundTriples
