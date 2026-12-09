module

public import Pigeonhole_Principle.ComparisonPresentationFormula
public import Pigeonhole_Principle.StarBlockSchemes

@[expose] public section

namespace Pigeonhole_Principle.ComparisonPresentation

open ExpArith ComparisonFormula

universe u

variable {n p : ℕ}

noncomputable def negative (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    FOFormula (p + 3) := (exists_uniform_negative_matrix.{u} ρ hρ).choose

theorem negative_isPi (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    (negative.{u} ρ hρ).IsPi n := (exists_uniform_negative_matrix.{u} ρ hρ).choose_spec.1

theorem negative_iff (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (M : Type u) [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    (v : Fin p → M) (x z : M) :
    (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
      ∃ t : M, FOHolds (negative.{u} ρ hρ) (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t) :=
  (exists_uniform_negative_matrix.{u} ρ hρ).choose_spec.2 M hI0 (Fin.snoc (Fin.snoc v x) z)

noncomputable def formula (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    FOFormula (p + 5) :=
  (exists_formula.{u} ρ (negative.{u} ρ hρ) hρ (negative_isPi ρ hρ)).choose

theorem formula_isPi (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    (formula.{u} ρ hρ).IsPi (n + 1) :=
  (exists_formula.{u} ρ (negative.{u} ρ hρ) hρ (negative_isPi ρ hρ)).choose_spec.1

theorem formula_iff (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (M : Type u) [ExpArith M] (hI : ModelsFirstOrderISigma (n + 1) M)
    (v : Fin p → M) (s x y i w : M) :
    FOHolds (formula.{u} ρ hρ)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) i) w) ↔
        Rel ρ (negative.{u} ρ hρ) v s x y i w :=
  (exists_formula.{u} ρ (negative.{u} ρ hρ) hρ (negative_isPi ρ hρ)).choose_spec.2
    M hI v s x y i w

noncomputable def coloring {M : Type u} [ExpArith M]
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (v : Fin p → M) (s A : M) (hA : A < exp2 s) : PresentedColoring (n + 1) M :=
  PresentedColoring.ofFormula (formula.{u} ρ hρ) (formula_isPi ρ hρ) (Fin.snoc v s) s A hA

variable {M : Type u} [ExpArith M]

theorem TableWitness.isPairWitnessTable {ρ : FOFormula (p + 2)} {α : FOFormula (p + 3)}
    {v : Fin p → M} {s w : M} (hI0 : ModelsISigma 0 M ∅)
    (hneg : ∀ x z, (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
      ∃ t, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t))
    (hw : TableWitness ρ α v s w) :
    IsPairWitnessTable ρ v s (mUnpair1 w) (mUnpair1 (mUnpair2 (mUnpair2 w))) := by
  have he := hw.2.exact hneg
  intro x hx y hy z hz
  have hp := unorderedPair_lt_bound hI0 hx hy
  exact he.2 _ hp (hw.1.2 _ hp) z hz

theorem rel_sound (hI : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    {s x y i w : M} (hw : Rel ρ (negative.{u} ρ hρ) v s x y i w) :
    RawColor ρ v s x y i ∧ ¬ RawCutoff ρ v (mUnpair1 w) x y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact (hw.1.isPairWitnessTable hI0 (negative_iff ρ hρ M hI0 v)).color_iff x y i |>.mp hw.2

theorem exists_common (hI : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M) (s B : M) :
    ∃ w : M, mUnpair1 w = B ∧ TableWitness ρ (negative.{u} ρ hρ) v s w ∧
      ∀ x y i : M, RawColor ρ v s x y i → ¬ RawCutoff ρ v B x y →
        Rel ρ (negative.{u} ρ hρ) v s x y i w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨A, hA, _hAc, hAs⟩ := exists_full_mask hI0 (pairIndexBound s)
  obtain ⟨T, C, hTC⟩ := exists_certifiedTable hI ρ hρ (negative.{u} ρ hρ)
    (negative_isPi ρ hρ) v (negative_iff ρ hρ M hI0 v) (pairIndexBound s) A B
  have hw : TableWitness ρ (negative.{u} ρ hρ) v s (pack B A T C) :=
    (tableWitness_pack hI0 ρ _ v s B A T C).mpr ⟨⟨hA, hAs⟩, hTC⟩
  have hB : mUnpair1 (pack B A T C) = B := mUnpair1_mPair hI0 _ _
  refine ⟨pack B A T C, hB, hw, fun x y i hcolor hsep ↦ ⟨hw, ?_⟩⟩
  apply (hw.isPairWitnessTable hI0 (negative_iff ρ hρ M hI0 v)).color_iff x y i |>.mpr
  exact ⟨hcolor, hB.symm ▸ hsep⟩

theorem coloring_rel_iff (hI : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) (v : Fin p → M)
    (s A : M) (hA : A < exp2 s) (x y i : M) :
    (coloring ρ hρ v s A hA).Rel x y i ↔ RawColor ρ v s x y i := by
  change (∃ w, FOHolds (formula ρ hρ) (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc v s) x) y) i) w)) ↔ _
  simp_rw [formula_iff ρ hρ M hI]
  constructor
  · rintro ⟨w, hw⟩
    exact (rel_sound hI ρ hρ v hw).1
  · intro hc
    have hc' := hc
    obtain ⟨hxy, _hy, z, hz, _hmin, _hi⟩ := hc
    obtain ⟨w, _hB, _hW, hw⟩ := exists_common hI ρ hρ v s (z + 1)
    refine ⟨w, hw x y i hc' ?_⟩
    rintro (heq | hn)
    · exact hxy.ne heq
    · apply hn
      exact ⟨z, ExpArith.lt_add_one z, by
        simpa only [min_eq_left hxy.le, max_eq_right hxy.le] using hz⟩

end Pigeonhole_Principle.ComparisonPresentation
