module

public import Pigeonhole_Principle.TowerBudgets
public import Pigeonhole_Principle.RobustReservoirRequirements
public import Pigeonhole_Principle.PairAvoidanceRequirements

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {A M : Type u} [ExpArith A] [ExpArith M]

theorem IsSigmaElementary.map_twStep {k : ℕ} {e : A → M}
    (he : IsSigmaElementary k e) (x : A) : e (twStep x) = twStep (e x) := by
  have h4 : e (4 : A) = (4 : M) := by simpa using he.map_natCast 4
  rw [twStep, twStep, he.map_exp2, he.map_mul, h4]

structure PairReservoir (hA1 : ModelsFirstOrderISigma 1 A)
    (e : A → M) (δ x : A) (y : M) where
  height : A
  budget : TowerBudget δ height
  mask : M
  mask_lt : mask < exp2 y
  card : cardMask y mask = e (towerM hA1 height x)

def ReservoirPair (y Y q : M) : Prop :=
  mUnpair1 q < mUnpair2 q ∧ mUnpair2 q < y ∧
    bitM Y (mUnpair1 q) = 1 ∧ bitM Y (mUnpair2 q) = 1

namespace PairReservoir

variable {hA1 : ModelsFirstOrderISigma 1 A} {e : A → M} {δ x : A} {y : M}

def support (R : PairReservoir hA1 e δ x y) : Set {q : M // q < pairIndexBound y} :=
  {q | ReservoirPair y R.mask q.val}

theorem support_mono (R S : PairReservoir hA1 e δ x y)
    (hsub : MaskSubset y S.mask R.mask) : S.support ⊆ R.support := by
  intro q hq
  exact ⟨hq.1, hq.2.1, hsub _ (hq.1.trans hq.2.1) hq.2.2.1,
    hsub _ hq.2.1 hq.2.2.2⟩

theorem card_two (R : PairReservoir hA1 e δ x y)
    {k : ℕ} (he : IsSigmaElementary k e) (hx : 2 ≤ e x) :
    2 ≤ cardMask y R.mask := by
  rw [R.card]
  exact hx.trans (he.strictMono.monotone (le_towerM hA1 R.height x))

theorem support_nonempty (R : PairReservoir hA1 e δ x y)
    {k : ℕ} (he : IsSigmaElementary k e) (hx : 2 ≤ e x)
    (hI0 : ModelsISigma 0 M ∅) : R.support.Nonempty := by
  obtain ⟨c, _hc, hentry, hinc⟩ := exists_coded_enumeration hI0 y R.mask 2 (R.card_two he hx)
  have h0 := hentry 0 ExpArith.two_pos
  have h1 := hentry 1 one_lt_two
  have h01 := hinc 0 1 zero_lt_one one_lt_two
  refine ⟨⟨mPair (seqAt y c 0) (seqAt y c 1),
    mPair_lt_pairIndexBound hI0 h0.1.le h1.1.le⟩, ?_⟩
  change ReservoirPair _ _ _
  simpa only [ReservoirPair, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
    And.intro h01 ⟨h1.1, h0.2.1, h1.2.1⟩

theorem exists_initial (hI0 : ModelsISigma 0 M ∅) (β : A)
    (hβ : TowerBudget δ β) (hy : y = e (towerM hA1 β x)) :
    Nonempty (PairReservoir hA1 e δ x y) := by
  obtain ⟨Y, hY, hc, _⟩ := exists_full_mask hI0 y
  exact ⟨⟨β, hβ, Y, hY, hc.trans hy⟩⟩

noncomputable def nextHeight (R : PairReservoir hA1 e δ x y) : A :=
  subM R.height (δ + 1)

noncomputable def nextSize (R : PairReservoir hA1 e δ x y) : A :=
  towerM hA1 R.nextHeight x

theorem nextSize_two (R : PairReservoir hA1 e δ x y)
    {k : ℕ} (he : IsSigmaElementary k e) (hx : 2 ≤ e x) : 2 ≤ e R.nextSize :=
  hx.trans (he.strictMono.monotone (le_towerM hA1 _ _))

theorem target_le_nextSize (R : PairReservoir hA1 e δ x y)
    {k : ℕ} (he : IsSigmaElementary k e) :
    e (towerM hA1 3 x) ≤ e R.nextSize := by
  apply he.strictMono.monotone
  apply towerM_mono_height hA1
  simpa only [Nat.cast_ofNat, nextHeight] using (R.budget.drop.nonstandard 3).le

theorem exponential_nextSize_le_card (R : PairReservoir hA1 e δ x y)
    {k : ℕ} (he : IsSigmaElementary k e) :
    exp2 (2 * e R.nextSize) ≤ cardMask y R.mask := by
  calc
    exp2 (2 * e R.nextSize) ≤ twStep (e R.nextSize) := by
      apply exp2_mono
      exact mul_le_mul_of_nonneg_right (by norm_num : (2 : M) ≤ 4) zero_le
    _ = e (twStep R.nextSize) := (he.map_twStep _).symm
    _ ≤ e (towerM hA1 R.height x) :=
      he.strictMono.monotone (R.budget.twStep_drop_le hA1 x)
    _ = cardMask y R.mask := R.card.symm

theorem refine_avoid (R : PairReservoir hA1 e δ x y)
    {k n : ℕ} (he : IsSigmaElementary k e) (hM : ModelsFirstOrderISigma n M)
    (P : M → M → Prop) (hP : PiDefinable n (fun v : Fin 2 → M ↦ P (v 0) (v 1)))
    (hno : ∀ H < exp2 y, e (towerM hA1 3 x) ≤ cardMask y H → ¬ PairClique y H P) :
    ∃ S : PairReservoir hA1 e δ x y,
      MaskSubset y S.mask R.mask ∧ PairClique y S.mask (fun u v ↦ ¬ P u v) := by
  obtain ⟨H, hH, hc, hsub, havoid⟩ := exists_pair_avoiding_mask hM P hP y R.mask
    (e R.nextSize) (e (towerM hA1 3 x)) R.mask_lt (R.target_le_nextSize he)
    (R.exponential_nextSize_le_card he) hno
  exact ⟨⟨R.nextHeight, R.budget.drop, H, hH, hc⟩, hsub, havoid⟩

theorem refine_array (R : PairReservoir hA1 e δ x y)
    {k : ℕ} (he : IsSigmaElementary k e) (hk : 1 ≤ k)
    (hM1 : ModelsFirstOrderISigma 1 M) (hx : 2 ≤ e x)
    (Φ : FOFormula 3) (p : M) (hrob : RobustIn hM1 e (e δ) Φ p)
    (h : ℕ) (L l : A) (hwidth : RobustWidths hM1 (e δ) (h : M) (e L) (e l))
    (F : M) :
    ∃ S : PairReservoir hA1 e δ x y, MaskSubset y S.mask R.mask ∧
      ∃ W Z : M, Selection (h : M) (e L) W (e l) ∧
        ∀ u v : M, u < v → v < y → bitM S.mask u = 1 → bitM S.mask v = 1 →
          ArrayWitnessList Φ p (h : M) (e L) W
            (rowAt F (mPair u v)) (rowAt Z (mPair u v)) := by
  have hA0 : ModelsISigma 0 A ∅ := (modelsFirstOrderISigma_iff 0 A).mp hA1.zero
  have hsize : towerM hM1 (e δ) (e R.nextSize) ≤ e (towerM hA1 R.height x) := by
    rw [← IsSigmaElementary.map_towerM (he.mono hk) hA1 hM1 δ R.nextSize]
    exact he.strictMono.monotone (R.budget.tower_delta_drop_le hA1 x)
  obtain ⟨H, hH, hc, hsub, W, Z, hW, hZ⟩ := hrob.reservoir_requirement he hA0
    h L l (towerM hA1 R.height x) R.nextSize hwidth (R.nextSize_two he hx)
    hsize y R.mask F R.card
  exact ⟨⟨R.nextHeight, R.budget.drop, H, hH, hc⟩, hsub, W, Z, hW, hZ⟩

end PairReservoir

end Pigeonhole_Principle
