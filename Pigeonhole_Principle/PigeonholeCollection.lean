module

public import Pigeonhole_Principle.PHPDefinitions
public import Pigeonhole_Principle.CollectionCoding
public import Pigeonhole_Principle.RankedInjection
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem modelsPHP_of_collection {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M) :
    ModelsPHP (n + 1) M := by
  intro p θ hθ v b hinj
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hR : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦
      FOHolds θ (Fin.snoc (Fin.snoc v (w 0)) (w 1)) ∧ w 1 < b) := by
    have hp := SigmaDefinable.of_formula_params (p := p) (q := 2) θ hθ v
    have hp' : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦
        FOHolds θ (Fin.snoc (Fin.snoc v (w 0)) (w 1))) := hp.congr (fun w ↦ by
      have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
      rw [hw, append_two]
      rfl)
    exact hp'.and_delta0 ((Delta0Function.var 1).lt (.const b))
  obtain ⟨K, c, _hc, hrow⟩ := hR.codedChoice_of_collection hI hB (b + 1)
    (fun x hx ↦ by obtain ⟨y, hy, hxy⟩ := hinj.1 x hx; exact ⟨y, hxy, hy⟩)
  obtain ⟨x, y, hxy, hy, heq⟩ := pigeonhole_seqAt_of_isigma0 hI0
    (fun x hx ↦ (hrow x hx).2)
  have hx : x < b + 1 := lt_trans hxy hy
  exact (ne_of_lt hxy) ((hinj.2 x hx y hy _ (hrow x hx).2 _ (hrow y hy).2
    (hrow x hx).1 (hrow y hy).1).mpr heq)

theorem PiDefinable.uniformBound_of_php {n : ℕ} {R : M → M → Prop}
    (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (hI : ModelsFirstOrderISigma n M) (hPHP : ModelsPHP (n + 1) M)
    (a : M) (hTotal : ∀ x < a, ∃ z : M, R x z) :
    ∃ W : M, ∀ x < a, ∃ z < W, R x z := by
  classical
  by_contra hbounded
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have ha : 0 < a := by
    by_contra h
    apply hbounded
    refine ⟨0, fun x hx ↦ ?_⟩
    exact (not_lt_of_ge (le_trans (le_of_not_gt h) zero_le) hx).elim
  let b := subM a 1
  have hba : b + 1 = a := subM_add_cancel
    (by simpa only [zero_add] using add_one_le_iff.mpr ha)
  obtain ⟨A, _hA, hcard, hall⟩ := exists_full_mask hI0 a
  have hTotal' : ∀ x < a, bitM A x = 1 → ∃ z, R x z := fun x hx _ ↦ hTotal x hx
  have hStages : ∀ W : M, ∃ D : M,
      (∀ x < a, bitM D x = 1 ↔ bitM A x = 1 ∧ ∃ z < W, R x z) ∧
        cardMask a D ≤ b := by
    intro W
    have hp : PiDefinable n (fun w : Fin 1 → M ↦ ∃ z < W, R (w 0) z) :=
      (hR.bounded_ex hI (.const W)).congr (fun _ ↦ Iff.rfl)
    obtain ⟨D, hD, hbits⟩ := hp.exists_bitmask hI a
    have hmissing : ∃ x < a, ¬ ∃ z < W, R x z := by
      by_contra h
      push Not at h
      exact hbounded ⟨W, h⟩
    obtain ⟨x, hx, hmiss⟩ := hmissing
    have hDx : bitM D x = 0 := by
      rcases bitM_eq_zero_or_one hI0 D x with hz | ho
      · exact hz
      · exact (hmiss ((hbits x hx).mp ho)).elim
    have hproper : cardMask a D < cardMask a A :=
      cardMask_lt_of_proper_subset hI0 a D A hD
        (fun t ht _ ↦ hall t ht) x hx (hall x hx) hDx
    refine ⟨D, fun t ht ↦ ?_, ?_⟩
    · exact (hbits t ht).trans ⟨fun h ↦ ⟨hall t ht, h⟩, And.right⟩
    · apply lt_add_one_iff.mp
      calc
        cardMask a D < cardMask a A := hproper
        _ = a := hcard
        _ = b + 1 := hba.symm
  obtain ⟨p, θ, hθ, v, hinj⟩ := exists_ranked_formulaInjection hI hR
    a A (b + 1) b hTotal' (by rw [hba, hcard]) hStages
  exact hPHP θ hθ v b hinj

theorem modelsCollection_of_php {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hPHP : ModelsPHP (n + 1) M) :
    ModelsFirstOrderBSigma (n + 1) M := by
  intro p φ hφ v a htotal
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_pairFold.{u} θ hθ
  have hpairTotal : ∀ x < a, ∃ q : M, FOHolds ψ (Fin.snoc (Fin.snoc v x) q) := by
    intro x hx
    obtain ⟨y, hy⟩ := htotal x hx
    obtain ⟨z, hz⟩ := (hθiff M hI0 (Fin.snoc (Fin.snoc v x) y)
      (emptySetAssignment M)).mp hy
    refine ⟨mPair y z, (hψiff M hI0 (Fin.snoc v x) (mPair y z)).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hz
  have hp := PiDefinable.of_formula_params (p := p) (q := 2) ψ hψ v
  have hR : PiDefinable n (fun w : Fin 2 → M ↦
      FOHolds ψ (Fin.snoc (Fin.snoc v (w 0)) (w 1))) := hp.congr (fun w ↦ by
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, append_two]
    rfl)
  obtain ⟨B, hB⟩ := hR.uniformBound_of_php hI hPHP a hpairTotal
  refine ⟨B, fun x hx ↦ ?_⟩
  obtain ⟨q, hq, hrel⟩ := hB x hx
  refine ⟨mUnpair1 q, lt_of_le_of_lt (mUnpair1_le hI0 q) hq, ?_⟩
  apply (hθiff M hI0 _ (emptySetAssignment M)).mpr
  exact ⟨mUnpair2 q, (hψiff M hI0 (Fin.snoc v x) q).mp hrel⟩

theorem modelsPHP_iff_collection {n : ℕ} (hI : ModelsFirstOrderISigma n M) :
    ModelsPHP (n + 1) M ↔ ModelsFirstOrderBSigma (n + 1) M :=
  ⟨modelsCollection_of_php hI, modelsPHP_of_collection hI⟩

end Pigeonhole_Principle
