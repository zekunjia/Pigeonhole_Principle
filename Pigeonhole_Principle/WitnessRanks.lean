module

public import Pigeonhole_Principle.CodedRanks
public import Pigeonhole_Principle.ArithDefinability
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def IsLeastRelWitness (R : M → M → Prop) (x z : M) : Prop :=
  R x z ∧ ∀ w < z, ¬ R x w

theorem exists_leastRelWitness {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (x : M) (hex : ∃ z, R x z) : ∃ z, IsLeastRelWitness R x z := by
  have hxPi : PiDefinable n (fun w : Fin 1 → M ↦ R x (w 0)) :=
    ArithDefinable.congr
      (ArithDefinable.specialize_last (ArithDefinable.reindex hR ![1, 0]) x)
      (fun _ ↦ Iff.rfl)
  exact ArithDefinable.exists_least hxPi hI hex

noncomputable def leastRelWitness {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (x : M) : M := by
  classical
  exact if h : ∃ z, R x z then Classical.choose (exists_leastRelWitness hI hR x h) else 0

theorem leastRelWitness_spec {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {x : M} (hex : ∃ z, R x z) : IsLeastRelWitness R x (leastRelWitness hI hR x) := by
  unfold leastRelWitness
  rw [dite_eq_left hex]
  exact Classical.choose_spec (exists_leastRelWitness hI hR x hex)

theorem leastRelWitness_le {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {x z : M} (hz : R x z) : leastRelWitness hI hR x ≤ z := by
  by_contra hnot
  exact (leastRelWitness_spec hI hR ⟨z, hz⟩).2 z (not_le.mp hnot) hz

noncomputable def witnessKey {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (x : M) : M := mPair (leastRelWitness hI hR x) x

theorem witnessKey_injective {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1))) :
    Function.Injective (witnessKey hI hR) := by
  intro x y hxy
  exact (mPair_injective ((modelsFirstOrderISigma_iff 0 M).mp hI.zero) hxy).2

theorem witnessKey_lt_iff {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {x : M} (hex : ∃ z, R x z) (t : M) :
    witnessKey hI hR x < t ↔ ∃ z < t, mPair z x < t ∧ R x z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  constructor
  · intro hkey
    exact ⟨leastRelWitness hI hR x,
      lt_of_le_of_lt (le_mPair_left hI0 _ _) hkey,
      hkey, (leastRelWitness_spec hI hR hex).1⟩
  · rintro ⟨z, _hzt, hpair, hz⟩
    exact lt_of_le_of_lt (mPair_mono_left hI0 (leastRelWitness_le hI hR hz)) hpair

def WitnessPredecessor (R : M → M → Prop) (A t x : M) : Prop :=
  bitM A x = 1 ∧ ∃ z < t, mPair z x < t ∧ R x z

theorem pi_witnessPredecessor {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1))) :
    PiDefinable n (fun w : Fin 3 → M ↦ WitnessPredecessor R (w 0) (w 1) (w 2)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hR4 : PiDefinable n (fun w : Fin 4 → M ↦ R (w 2) (w 3)) :=
    hR.reindex ![2, 3]
  have hPair : Delta0Definable (fun w : Fin 4 → M ↦ mPair (w 3) (w 2) < w 1) :=
    (Delta0Function.pair hI0 (.var 3) (.var 2)).lt (.var 1)
  have hEx : PiDefinable n (fun w : Fin 3 → M ↦
      ∃ z < w 1, R (w 2) z ∧ mPair z (w 2) < w 1) :=
    ((hR4.and_delta0 hPair).bounded_ex hI (.var 1)).congr (fun _ ↦ Iff.rfl)
  have hBit : Delta0Definable (fun w : Fin 3 → M ↦ bitM (w 0) (w 2) = 1) :=
    (Delta0Function.bit hI0 (.var 0) (.var 2)).eq (.const 1)
  exact (hEx.and_delta0 hBit).congr (fun _ ↦ by
    constructor
    · rintro ⟨⟨z, hz, hRz, hpz⟩, hbit⟩
      exact ⟨hbit, z, hz, hpz, hRz⟩
    · rintro ⟨hbit, z, hz, hpz, hRz⟩
      exact ⟨⟨z, hz, hRz, hpz⟩, hbit⟩)

theorem witnessPredecessor_iff {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {B A : M} (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z)
    (t : M) {x : M} (hx : x < B) :
    WitnessPredecessor R A t x ↔ bitM A x = 1 ∧ witnessKey hI hR x < t := by
  constructor
  · rintro ⟨hAx, hz⟩
    exact ⟨hAx, (witnessKey_lt_iff hI hR (hTotal x hx hAx) t).mpr hz⟩
  · rintro ⟨hAx, hkey⟩
    exact ⟨hAx, (witnessKey_lt_iff hI hR (hTotal x hx hAx) t).mp hkey⟩

theorem hasCodedWitnessInitials {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z) :
    HasCodedOrderInitials B A (witnessKey hI hR) := by
  intro t
  have hP : PiDefinable n (fun w : Fin 1 → M ↦ WitnessPredecessor R A t (w 0)) :=
    (pi_witnessPredecessor hI hR).comp
      ![(fun _ : Fin 1 → M ↦ A), (fun _ ↦ t), (fun w ↦ w 0)]
      (by intro j; fin_cases j; exact .const A; exact .const t; exact .var 0)
  obtain ⟨C, hC, hbits⟩ := hP.exists_bitmask hI B
  exact ⟨C, hC, fun x hx ↦ (hbits x hx).trans (witnessPredecessor_iff hI hR hTotal t hx)⟩

noncomputable def witnessRank {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    (B A : M) (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z) (x : M) : M :=
  orderRank (hasCodedWitnessInitials hI hR B A hTotal) x

theorem witnessRank_lt_card {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {B A : M} (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z)
    {x : M} (hx : x < B) (hAx : bitM A x = 1) :
    witnessRank hI hR B A hTotal x < cardMask B A :=
  orderRank_lt_card ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)
    (hasCodedWitnessInitials hI hR B A hTotal) hx hAx

theorem witnessRank_injective {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {B A : M} (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z) :
    Set.InjOn (witnessRank hI hR B A hTotal) {x : M | x < B ∧ bitM A x = 1} :=
  orderRank_injective ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)
    (hasCodedWitnessInitials hI hR B A hTotal) (witnessKey_injective hI hR)

theorem witnessRank_add_one_le_stage {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {B A D : M} (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z)
    {x : M} (hx : x < B) (hAx : bitM A x = 1)
    (hstage : ∀ y < B, bitM D y = 1 ↔
      bitM A y = 1 ∧ ∃ z < witnessKey hI hR x + 1, R y z) :
    witnessRank hI hR B A hTotal x + 1 ≤ cardMask B D := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  apply orderRank_add_one_le_stage hI0 (hasCodedWitnessInitials hI hR B A hTotal) hx hAx
  intro y hy hAy hkey
  refine (hstage y hy).mpr ⟨hAy, leastRelWitness hI hR y, ?_,
    (leastRelWitness_spec hI hR (hTotal y hy hAy)).1⟩
  exact lt_of_le_of_lt (le_trans (le_mPair_left hI0 _ _) hkey) (ExpArith.lt_add_one _)

theorem IsLeastRelWitness.unique {R : M → M → Prop} {x z z' : M}
    (hz : IsLeastRelWitness R x z) (hz' : IsLeastRelWitness R x z') : z = z' := by
  apply le_antisymm
  · by_contra h
    exact hz.2 z' (not_le.mp h) hz'.1
  · by_contra h
    exact hz'.2 z (not_le.mp h) hz.1

def WitnessRankRelation (R : M → M → Prop) (B A x y : M) : Prop :=
  x < B ∧ bitM A x = 1 ∧ ∃ z C : M,
    IsLeastRelWitness R x z ∧ C < exp2 B ∧
      (∀ u < B, bitM C u = 1 ↔ WitnessPredecessor R A (mPair z x) u) ∧
      cardMask B C = y

theorem witnessRankRelation_iff {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {R : M → M → Prop} (hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)))
    {B A : M} (hTotal : ∀ x < B, bitM A x = 1 → ∃ z, R x z) (x y : M) :
    WitnessRankRelation R B A x y ↔
      x < B ∧ bitM A x = 1 ∧ y = witnessRank hI hR B A hTotal x := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let hc := hasCodedWitnessInitials hI hR B A hTotal
  constructor
  · rintro ⟨hx, hAx, z, C, hz, _hC, hCbits, hcard⟩
    have hzLeast := hz.unique (leastRelWitness_spec hI hR (hTotal x hx hAx))
    have hkey : mPair z x = witnessKey hI hR x := congrArg (fun z ↦ mPair z x) hzLeast
    have hbits : ∀ u < B, bitM C u = bitM (orderInitialMask hc (witnessKey hI hR x)) u := by
      intro u hu
      apply bitM_eq_of_one_iff hI0
      have hpIff : WitnessPredecessor R A (mPair z x) u ↔
          bitM A u = 1 ∧ witnessKey hI hR u < witnessKey hI hR x := by
        rw [hkey]
        exact witnessPredecessor_iff hI hR hTotal _ hu
      exact (hCbits u hu).trans (hpIff.trans
        ((orderInitialMask_spec hc (witnessKey hI hR x)).2 u hu).symm)
    have hcard' := cardMask_congr hI0 B C (orderInitialMask hc (witnessKey hI hR x)) hbits
    exact ⟨hx, hAx, hcard.symm.trans hcard'⟩
  · rintro ⟨hx, hAx, hy⟩
    refine ⟨hx, hAx, leastRelWitness hI hR x,
      orderInitialMask hc (witnessKey hI hR x),
      leastRelWitness_spec hI hR (hTotal x hx hAx),
      (orderInitialMask_spec hc _).1, ?_, hy.symm⟩
    intro u hu
    exact ((orderInitialMask_spec hc _).2 u hu).trans
      (witnessPredecessor_iff hI hR hTotal _ hu).symm

end Pigeonhole_Principle
