module

public import Pigeonhole_Principle.GroundInjectionConsequences
public import Pigeonhole_Principle.UniformPairFormulas
public import Pigeonhole_Principle.UniversalWitnessSystems
public import Pigeonhole_Principle.GraphSystemStage
public import Pigeonhole_Principle.WeightedUnitEquivalence

@[expose] public section

namespace Pigeonhole_Principle.GroundGraphSystem

open ExpArith GroundInjection

universe u

theorem exists_graphWitnessFormula {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n) :
    ∃ ρ : FOFormula 3, ρ.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (d x q : M),
        FOHolds ρ ![d, x, q] ↔
          mUnpair1 q < d ∧ FOHolds γ ![d, x, mUnpair1 q, mUnpair2 q] := by
  let guard : FOFormula 4 := .lt (.var 2) (.var 0)
  obtain ⟨η, hη, hηiff⟩ := exists_isPi_and_sigma0.{u} hγ guard (.lt _ _)
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_isPi_pairFold.{u} η hη
  refine ⟨ρ, hρ, fun M _ hI0 d x q ↦ ?_⟩
  have hv : Fin.snoc ![d, x] q = ![d, x, q] := by ext i; fin_cases i <;> rfl
  have hw : Fin.snoc (Fin.snoc ![d, x] (mUnpair1 q)) (mUnpair2 q) =
      ![d, x, mUnpair1 q, mUnpair2 q] := by ext i; fin_cases i <;> rfl
  rw [← hv, hρiff M hI0, hw]
  change η.Holds _ (emptySetAssignment M) ↔ _
  rw [hηiff M]
  simpa [guard, FOHolds] using
    (and_comm (a := FOHolds γ ![d, x, mUnpair1 q, mUnpair2 q])
      (b := mUnpair1 q < d))

noncomputable def graphWitnessFormula {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n) :
    FOFormula 3 := Classical.choose (exists_graphWitnessFormula.{u} γ hγ)

theorem graphWitnessFormula_isPi {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n) :
    (graphWitnessFormula.{u} γ hγ).IsPi n :=
  (Classical.choose_spec (exists_graphWitnessFormula.{u} γ hγ)).1

theorem graphWitnessFormula_iff {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅) (d x q : M) :
    FOHolds (graphWitnessFormula.{u} γ hγ) ![d, x, q] ↔
      mUnpair1 q < d ∧ FOHolds γ ![d, x, mUnpair1 q, mUnpair2 q] :=
  (Classical.choose_spec (exists_graphWitnessFormula.{u} γ hγ)).2 M hI0 d x q

variable {n : ℕ} {M : Type u} [ExpArith M]

noncomputable def graphSystem (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (d : M) : WitnessSystem n M :=
  ⟨1, graphWitnessFormula.{u} γ hγ, graphWitnessFormula_isPi γ hγ, ![d], 2 * d,
    Classical.choose (exists_fullIntervalCode hI0 (2 * d)),
    (Classical.choose_spec (exists_fullIntervalCode hI0 (2 * d))).1⟩

theorem full_domain (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (d : M) :
    IsFullIntervalCode (2 * d) (graphSystem γ hγ hI0 d).code :=
  Classical.choose_spec (exists_fullIntervalCode hI0 (2 * d))

theorem mem_iff (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (d x : M) :
    (graphSystem γ hγ hI0 d).Mem x ↔ x < 2 * d :=
  ⟨And.left, fun hx ↦ ⟨hx, (full_domain γ hγ hI0 d).2 x hx⟩⟩

theorem rel_iff (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (d x q : M) :
    (graphSystem γ hγ hI0 d).Rel x q ↔
      mUnpair1 q < d ∧ FOHolds γ ![d, x, mUnpair1 q, mUnpair2 q] := by
  have hv : Fin.snoc (Fin.snoc ![d] x) q = ![d, x, q] := by
    ext i; fin_cases i <;> rfl
  change FOHolds (graphWitnessFormula γ hγ) (Fin.snoc (Fin.snoc ![d] x) q) ↔ _
  rw [hv]
  exact graphWitnessFormula_iff γ hγ hI0 d x q

theorem domain_card (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (d : M) :
    cardMask (graphSystem γ hγ hI0 d).bound (graphSystem γ hγ hI0 d).code = 2 * d := by
  obtain ⟨A, hA, hcard, hfull⟩ := exists_full_mask hI0 (2 * d)
  have heq := (full_domain γ hγ hI0 d).unique hI0 ⟨hA, hfull⟩
  change cardMask (2 * d) _ = 2 * d
  rw [heq]
  exact hcard

theorem total (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) {d : M}
    (hG : IsInjectionInto (MatrixGraph γ d) d) :
    (graphSystem γ hγ hI0 d).Total := by
  intro x _hx
  obtain ⟨y, w, hw⟩ := hG.1 x
  refine ⟨mPair y w, (rel_iff γ hγ hI0 d x _).mpr ?_⟩
  simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
    And.intro (hG.2.1 x y ⟨w, hw⟩) hw

theorem stage_card_le (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) {d : M}
    (hG : IsInjectionInto (MatrixGraph γ d) d) {W D : M}
    (hD : (graphSystem γ hγ hI0 d).IsStage W D) :
    cardMask (2 * d) D ≤ d := by
  apply stage_card_le_of_witness_injection hI (graphSystem γ hγ hI0 d)
    mUnpair1 (Delta0Function.unpair1 hI0) d _ _ hD
  · intro x _hx q hq
    exact ((rel_iff γ hγ hI0 d x q).mp hq).1
  · intro x _hx x' _hx' q q' hq hq' heq
    have hx := ((rel_iff γ hγ hI0 d x q).mp hq).2
    have hx' := ((rel_iff γ hγ hI0 d x' q').mp hq').2
    apply hG.2.2.2 x x' (mUnpair1 q) ⟨mUnpair2 q, hx⟩
    rw [heq]
    exact ⟨mUnpair2 q', hx'⟩

theorem not_unitHalf (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) {d : M}
    (_hd : 0 < d) (hG : IsInjectionInto (MatrixGraph γ d) d) :
    ¬ (graphSystem γ hγ hI0 d).UnitHalf := by
  let S := graphSystem γ hγ hI0 d
  have hcard : cardMask S.bound S.code = 2 * d := domain_card γ hγ hI0 d
  intro hhalf
  obtain ⟨W, E, hE, hsmall⟩ := hhalf
  obtain ⟨D, hD⟩ := S.stage_exists hI W
  have hstage : cardMask S.bound D ≤ d := stage_card_le γ hγ hI hI0 hG hD
  have hpart := S.stage_remaining_card hI0 hD hE
  rw [hcard] at hsmall hpart
  have hrem : cardMask S.bound E < d := by
    by_contra hnot
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left (not_lt.mp hnot) zero_le) hsmall
  have hcontr : 2 * d < 2 * d := by
    calc
      2 * d = cardMask S.bound D + cardMask S.bound E := hpart.symm
      _ < d + d := add_lt_add_of_le_of_lt hstage hrem
      _ = 2 * d := (two_mul d).symm
  exact lt_irrefl _ hcontr

theorem not_halfConcentrated (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) {d : M}
    (hd : 0 < d) (hG : IsInjectionInto (MatrixGraph γ d) d) :
    ¬ (graphSystem γ hγ hI0 d).HalfConcentrated := by
  let S := graphSystem γ hγ hI0 d
  intro hhalf
  apply not_unitHalf γ hγ hI hI0 hd hG
  have hpos : 0 < cardMask S.bound S.code := by
    rw [domain_card γ hγ hI0 d]
    exact mul_pos ExpArith.two_pos hd
  obtain ⟨μ, hu, hnorm⟩ := CodedWeight.exists_unit hI0 S.bound S.code
  obtain ⟨W, E, hE, hsmall⟩ := hhalf μ (hnorm.symm ▸ hpos)
  obtain ⟨H, hH, hcard⟩ := S.unit_weight_remaining hI0 μ hu hE
  exact ⟨W, H, hH, by simpa only [hcard, hnorm] using hsmall⟩

theorem not_concentrated (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) {d : M}
    (hd : 0 < d) (hG : IsInjectionInto (MatrixGraph γ d) d) :
    ¬ (graphSystem γ hγ hI0 d).Concentrated :=
  fun h ↦ not_halfConcentrated γ hγ hI hI0 hd hG h.halfConcentrated

theorem not_rowConcentrated (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅) {d : M}
    (hd : 0 < d) (hG : IsInjectionInto (MatrixGraph γ d) d) :
    ¬ (graphSystem γ hγ hI0 d).RowConcentrated :=
  fun h ↦ not_concentrated γ hγ hI hI0 hd hG (h.concentrated hI0)

end Pigeonhole_Principle.GroundGraphSystem
