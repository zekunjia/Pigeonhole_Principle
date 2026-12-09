module

public import Pigeonhole_Principle.ConcentratedRankSystem

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n p : ℕ} {M : Type*} [ExpArith M]

namespace PresentedInjection

def GraphRelation (η : FOFormula (p + 3)) (v : Fin p → M) (b x z : M) : Prop :=
  mUnpair1 z < b ∧ FOHolds η
    (Fin.snoc (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) (mUnpair2 z))

theorem pi_graphRelation (hI0 : ModelsISigma 0 M ∅)
    (η : FOFormula (p + 3)) (hη : η.IsPi n) (v : Fin p → M) (b : M) :
    PiDefinable n (fun w : Fin 2 → M ↦ GraphRelation η v b (w 0) (w 1)) := by
  have hbase : PiDefinable n (fun w : Fin 3 → M ↦
      FOHolds η (Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2))) := by
    refine (PiDefinable.of_formula_params (p := p) (q := 3) η hη v).congr ?_
    intro w
    have hw : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw, append_three]
    rfl
  exact ((hbase.comp ![fun w : Fin 2 → M ↦ w 0,
    fun w ↦ mUnpair1 (w 1), fun w ↦ mUnpair2 (w 1)]
    (by intro i; fin_cases i; exact .var 0;
        exact .unpairLeft hI0 (.var 1); exact .unpairRight hI0 (.var 1))).and_delta0
      ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.const b))).congr (fun _ ↦ and_comm)

noncomputable def graphSystem (hI0 : ModelsISigma 0 M ∅)
    (η : FOFormula (p + 3)) (hη : η.IsPi n) (v : Fin p → M) (a b : M) : WitnessSystem n M :=
  WitnessSystem.fromPredicate (pi_graphRelation hI0 η hη v b) a
    (exists_full_mask hI0 a).choose (exists_full_mask hI0 a).choose_spec.1

theorem graphSystem_mem (hI0 : ModelsISigma 0 M ∅)
    (η : FOFormula (p + 3)) (hη : η.IsPi n) (v : Fin p → M) (a b x : M) :
    (graphSystem hI0 η hη v a b).Mem x ↔ x < a := by
  simp only [graphSystem, WitnessSystem.Mem, WitnessSystem.fromPredicate_bound,
    WitnessSystem.fromPredicate_code]
  exact ⟨And.left, fun hx ↦ ⟨hx, (exists_full_mask hI0 a).choose_spec.2.2 x hx⟩⟩

theorem graphSystem_rel (hI0 : ModelsISigma 0 M ∅)
    (η : FOFormula (p + 3)) (hη : η.IsPi n) (v : Fin p → M) (a b x z : M) :
    (graphSystem hI0 η hη v a b).Rel x z ↔ GraphRelation η v b x z :=
  WitnessSystem.rel_fromPredicate _ _ _ _ x z

end PresentedInjection

def ModelsHalfConcentratedPHP (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ (hI0 : ModelsISigma 0 M ∅) (p : ℕ) (η : FOFormula (p + 3)) (hη : η.IsPi n)
    (v : Fin p → M) (b : M), 1 ≤ b →
      (PresentedInjection.graphSystem hI0 η hη v (b + 1) b).HalfConcentrated →
        ¬ FormulaInjection η.ex v (b + 1) b

theorem exists_presented_concentratedInjection
    (hI : ModelsFirstOrderISigma n M) (S : WitnessSystem n M)
    (a b : M) (hdom : ∀ x, S.Mem x ↔ x < a) (hTotal : S.Total)
    (hhalf : S.HalfConcentrated)
    (hbound : ∀ x, S.Mem x → ∀ z, S.Rel x z → mUnpair1 z < b)
    (hfun : ∀ x, S.Mem x → ∀ x', S.Mem x' → ∀ z z',
      S.Rel x z → S.Rel x' z' → (x = x' ↔ mUnpair1 z = mUnpair1 z')) :
    ∃ p : ℕ, ∃ η : FOFormula (p + 3), ∃ hη : η.IsPi n, ∃ v : Fin p → M,
      FormulaInjection η.ex v a b ∧
        (PresentedInjection.graphSystem ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)
          η hη v a b).HalfConcentrated := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hR : PiDefinable n (fun w : Fin 3 → M ↦ S.Rel (w 0) (mPair (w 1) (w 2))) :=
    (S.pi_relation.comp ![fun w : Fin 3 → M ↦ w 0, fun w ↦ mPair (w 1) (w 2)]
      (by intro i; fin_cases i; exact .var 0; exact .pair hI0 (.var 1) (.var 2))).congr
        (fun _ ↦ Iff.rfl)
  obtain ⟨p, v, η, hη, hηiff⟩ := hR
  have hev (x y w : M) :
      FOHolds η (Fin.snoc (Fin.snoc (Fin.snoc v x) y) w) ↔ S.Rel x (mPair y w) := by
    simpa [append_three] using hηiff ![x, y, w]
  have hex (x y : M) : FOHolds η.ex (Fin.snoc (Fin.snoc v x) y) ↔
      ∃ w : M, S.Rel x (mPair y w) := by
    rw [FOHolds, L2Formula.holds_ex]
    exact exists_congr fun w ↦ hev x y w
  have hF : FormulaInjection η.ex v a b := by
    constructor
    · intro x hx
      obtain ⟨z, hz⟩ := hTotal x ((hdom x).mpr hx)
      refine ⟨mUnpair1 z, hbound x ((hdom x).mpr hx) z hz, (hex x _).mpr ?_⟩
      exact ⟨mUnpair2 z, by simpa only [mPair_mUnpair hI0] using hz⟩
    · intro x hx x' hx' y _hy y' _hy' hxy hx'y'
      obtain ⟨z, hz⟩ := (hex x y).mp hxy
      obtain ⟨z', hz'⟩ := (hex x' y').mp hx'y'
      simpa only [mUnpair1_mPair hI0] using
        hfun x ((hdom x).mpr hx) x' ((hdom x').mpr hx') _ _ hz hz'
  let G := PresentedInjection.graphSystem hI0 η hη v a b
  have hG : G.HalfConcentrated := by
    apply WitnessSystem.halfConcentrated_of_witness_pullback hI S G id (.var 0)
      (fun x hx ↦ (hdom x).mpr ((PresentedInjection.graphSystem_mem hI0 η hη v a b x).mp hx))
      _ hhalf
    intro x hx z hz
    change S.Rel x z at hz
    have hSx := (hdom x).mpr ((PresentedInjection.graphSystem_mem hI0 η hη v a b x).mp hx)
    apply (PresentedInjection.graphSystem_rel hI0 η hη v a b x z).mpr
    exact ⟨hbound x hSx z hz, (hev x _ _).mpr (by simpa only [mPair_mUnpair hI0] using hz)⟩
  exact ⟨p, η, hη, v, hF, hG⟩

end Pigeonhole_Principle
