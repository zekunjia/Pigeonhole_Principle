module

public import Pigeonhole_Principle.ColoringSystems
public import Pigeonhole_Principle.CertifiedTableExactness

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace PresentedColoring

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]

theorem Presents.otherColor_iff_not {P : PresentedColoring n M}
    (hP : P.Presents) {x y i : M} (hx : x < P.bound) (hy : y < P.bound)
    (hxy : x < y) (hAx : bitM P.code x = 1) (hAy : bitM P.code y = 1)
    (hi : i < 2) : P.Rel x y (otherColor i) ↔ ¬ P.Rel x y i := by
  obtain ⟨j, hj, huniq⟩ := hP x hx y hy hxy hAx hAy
  constructor
  · intro ho hrel
    exact otherColor_ne hi ((huniq (otherColor i) ⟨otherColor_lt_two i, ho⟩).trans
      (huniq i ⟨hi, hrel⟩).symm)
  · intro hnot
    have hji : j ≠ i := fun heq ↦ hnot (heq ▸ hj.2)
    rcases eq_zero_or_one_of_lt_two hi with rfl | rfl <;>
      rcases eq_zero_or_one_of_lt_two hj.1 with rfl | rfl
    · exact (hji rfl).elim
    · simpa only [otherColor, ↓reduceIte] using hj.2
    · simpa only [otherColor, one_ne_zero, ↓reduceIte] using hj.2
    · exact (hji rfl).elim

private def pairWitness (P : PresentedColoring n M) (x w : M) : Prop :=
  mUnpair1 w < 2 ∧
    FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.values
      (mUnpair1 x)) (mUnpair2 x)) (mUnpair1 w)) (mUnpair2 w))

private theorem exists_pairWitness_iff (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (x : M) :
    (∃ w : M, pairWitness P x w) ↔
      ∃ i < 2, P.Rel (mUnpair1 x) (mUnpair2 x) i := by
  constructor
  · rintro ⟨w, hi, hz⟩
    exact ⟨mUnpair1 w, hi, mUnpair2 w, hz⟩
  · rintro ⟨i, hi, z, hz⟩
    refine ⟨mPair i z, ?_⟩
    simpa only [pairWitness, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      And.intro hi hz

private theorem pair_total_iff_presents (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem n M)
    (hmem : ∀ x : M, S.Mem x ↔ PairSystemDomain P.bound P.code x)
    (hrel : ∀ x w : M, S.Rel x w ↔ pairWitness P x w)
    (hno : P.NoConflict) : S.Total ↔ P.Presents := by
  have hex (x : M) : (∃ w : M, S.Rel x w) ↔
      ∃ i < 2, P.Rel (mUnpair1 x) (mUnpair2 x) i :=
    (exists_congr (hrel x)).trans (exists_pairWitness_iff P hI0 x)
  constructor
  · intro ht x hx y hy hxy hAx hAy
    have hd : PairSystemDomain P.bound P.code (mPair x y) :=
      ⟨x, hx, y, hy, hxy, hAx, hAy, rfl⟩
    have hc := (hex (mPair x y)).mp (ht _ ((hmem _).mpr hd))
    simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] at hc
    exact twoColor_unique_of_total_no_conflict hc (hno x hx y hy hxy hAx hAy)
  · intro hP x hx
    obtain ⟨u, hu, v, hv, huv, hAu, hAv, rfl⟩ := (hmem x).mp hx
    obtain ⟨i, hi, _⟩ := hP u hu v hv huv hAu hAv
    apply (hex _).mpr
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      (show ∃ i < 2, P.Rel u v i from ⟨i, hi⟩)

private def oppositeWitness (P : PresentedColoring n M) (x w : M) : Prop :=
  mUnpair2 x < 2 ∧ mUnpair1 w < mUnpair1 (mUnpair2 w) ∧
    bitM (mUnpair1 x) (mUnpair1 w) = 1 ∧
    bitM (mUnpair1 x) (mUnpair1 (mUnpair2 w)) = 1 ∧
    FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.values
      (mUnpair1 w)) (mUnpair1 (mUnpair2 w))) (otherColor (mUnpair2 x)))
      (mUnpair2 (mUnpair2 w)))

private theorem opposite_total_iff_noHomogeneous (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (a : M) (S : WitnessSystem n M)
    (hmem : ∀ x : M, S.Mem x ↔ OppositeSystemDomain P.bound P.code a x)
    (hrel : ∀ x w : M, S.Rel x w ↔ oppositeWitness P x w)
    (hP : P.Presents) : S.Total ↔ P.NoHomogeneous a := by
  change S.Total ↔ ¬ ∃ c : M, ∃ i < 2,
    HomogeneousSubsetSequence P.Rel P.bound P.code a c i
  rw [no_homogeneousSubsetSequence_iff hI0]
  constructor
  · intro ht H hH i hi
    have hd : OppositeSystemDomain P.bound P.code a (mPair H i) :=
      ⟨H, i, hi, hH, rfl⟩
    obtain ⟨w, hw⟩ := ht _ ((hmem _).mpr hd)
    have hw' := (hrel _ _).mp hw
    simp only [oppositeWitness, mUnpair1_mPair hI0, mUnpair2_mPair hI0] at hw'
    obtain ⟨_, huv, hHu, hHv, hz⟩ := hw'
    have hu := lt_bound_of_bitM_one hH.1 hHu
    have hv := lt_bound_of_bitM_one hH.1 hHv
    refine ⟨mUnpair1 w, hu, mUnpair1 (mUnpair2 w), hv, hHu, hHv, huv, ?_⟩
    apply (hP.otherColor_iff_not hu hv huv (hH.2.2 _ hu hHu) (hH.2.2 _ hv hHv) hi).mp
    exact ⟨mUnpair2 (mUnpair2 w), hz⟩
  · intro hno x hx
    obtain ⟨H, i, hi, hH, rfl⟩ := (hmem x).mp hx
    obtain ⟨u, hu, v, hv, hHu, hHv, huv, hnot⟩ := hno H hH i hi
    have ho : P.Rel u v (otherColor i) :=
      (hP.otherColor_iff_not hu hv huv (hH.2.2 _ hu hHu) (hH.2.2 _ hv hHv) hi).mpr hnot
    obtain ⟨z, hz⟩ := ho
    refine ⟨mPair u (mPair v z), (hrel _ _).mpr ?_⟩
    simpa only [oppositeWitness, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      (show i < 2 ∧ u < v ∧ bitM H u = 1 ∧ bitM H v = 1 ∧
        FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.values u) v)
          (otherColor i)) z) from ⟨hi, huv, hHu, hHv, hz⟩)

theorem pairSystem_total_iff (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (hno : P.NoConflict) :
    (P.pairSystem hI0).Total ↔ P.Presents :=
  pair_total_iff_presents P hI0 (P.pairSystem hI0)
    (P.pairSystem_mem hI0) (P.pairSystem_rel hI0) hno

theorem oppositeSystem_total_iff (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (a : M) (hP : P.Presents) :
    (P.oppositeSystem hI0 a).Total ↔ P.NoHomogeneous a :=
  opposite_total_iff_noHomogeneous P hI0 a (P.oppositeSystem hI0 a)
    (P.oppositeSystem_mem hI0 a) (P.oppositeSystem_rel hI0 a) hP

theorem pairSystem_map_total_iff (P : PresentedColoring (n + 1) M)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    {e : M → N} (he : IsSigmaElementary (n + 2) e) (hP : P.Presents) :
    ((P.pairSystem hM0).map he).Total ↔ (P.map he).Presents :=
  pair_total_iff_presents (P.map he) hN0 ((P.pairSystem hM0).map he)
    (P.pairSystem_map_mem hM0 hN0 he) (P.pairSystem_map_rel hM0 hN0 he)
    (hP.noConflict.map hM0 hN0 he)

theorem oppositeSystem_map_total_iff (P : PresentedColoring (n + 1) M)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    {e : M → N} (he : IsSigmaElementary (n + 2) e) (a : M)
    (hP : (P.map he).Presents) :
    ((P.oppositeSystem hM0 a).map he).Total ↔ (P.map he).NoHomogeneous (e a) :=
  opposite_total_iff_noHomogeneous (P.map he) hN0 (e a)
    ((P.oppositeSystem hM0 a).map he)
    (P.oppositeSystem_map_mem hM0 hN0 he a) (P.oppositeSystem_map_rel hM0 hN0 he a) hP

end PresentedColoring

end Pigeonhole_Principle
