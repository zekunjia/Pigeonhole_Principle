module

public import Pigeonhole_Principle.ColoringPreservationDefinitions
public import Pigeonhole_Principle.ColoringSystemTotality

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

namespace PresentedColoring

def SystemsConcentrated (P : PresentedColoring (n + 1) M)
    (hM0 : ModelsISigma 0 M ∅) (a : M) : Prop :=
  (P.pairSystem hM0).Concentrated ∧ (P.oppositeSystem hM0 a).Concentrated

end PresentedColoring

theorem concentrated_of_coloring_preservable
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (P : PresentedColoring (n + 1) M) (hP : P.Presents) (a : M)
    (h : P.HasBadWPHPExtension a) :
    P.SystemsConcentrated ((modelsFirstOrderISigma_iff 0 M).mp hM.zero) a := by
  let hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  obtain ⟨N, arith, e, he, hN, hW, hPN, hno⟩ := h
  let _ : ExpArith N := arith
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  have hp : ((P.pairSystem hM0).map he).Total :=
    (P.pairSystem_map_total_iff hM0 hN0 he hP).mpr hPN
  have ho : ((P.oppositeSystem hM0 a).map he).Total :=
    (P.oppositeSystem_map_total_iff hM0 hN0 he a hPN).mpr hno
  exact ⟨(concentration_of_total_in_weakPigeonhole_extension hM hN he hW (P.pairSystem hM0) hp).2.1,
    (concentration_of_total_in_weakPigeonhole_extension hM hN he hW (P.oppositeSystem hM0 a) ho).2.1⟩

variable [Countable M]

/-- One cofinal extension satisfying weak pigeonhole preserves an entire family of pair
colorings and their excluded homogeneous sizes, provided their witness systems are
concentrated. -/
theorem exists_extension_preserving_colorings
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (requests : Set (PresentedColoring (n + 1) M × M))
    (hp : ∀ q ∈ requests, q.1.Presents)
    (_ha : ∀ q ∈ requests, 2 ≤ q.2)
    (hc : ∀ q ∈ requests,
      q.1.SystemsConcentrated ((modelsFirstOrderISigma_iff 0 M).mp hM.zero) q.2)
    (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I) :
    HasCommonBadWPHPExtension requests cuts := by
  let hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  let systems : Set (WitnessSystem (n + 1) M) :=
    {S | ∃ q ∈ requests, S = q.1.pairSystem hM0 ∨ S = q.1.oppositeSystem hM0 q.2}
  have hs : ∀ S ∈ systems, S.HalfConcentrated := by
    rintro S ⟨q, hq, rfl | rfl⟩
    · exact (hc q hq).1.halfConcentrated
    · exact (hc q hq).2.halfConcentrated
  obtain ⟨K, arith, e, he, hKcount, hK, hW, hcof, hsystems, hCut⟩ :=
    exists_common_extension_of_half_concentrated_systems hM systems cuts hcount hcuts hs
  let _ : ExpArith K := arith
  have hK0 : ModelsISigma 0 K ∅ := (modelsFirstOrderISigma_iff 0 K).mp hK.zero
  refine ⟨K, arith, e, he, hKcount, hK, hW, hcof, ?_, hCut⟩
  intro q hq
  have hpair : ((q.1.pairSystem hM0).map he).Total :=
    (hsystems _ ⟨q, hq, Or.inl rfl⟩).2
  have hopp : ((q.1.oppositeSystem hM0 q.2).map he).Total :=
    (hsystems _ ⟨q, hq, Or.inr rfl⟩).2
  have hpresent := (q.1.pairSystem_map_total_iff hM0 hK0 he (hp q hq)).mp hpair
  exact ⟨hpresent, (q.1.oppositeSystem_map_total_iff hM0 hK0 he q.2 hpresent).mp hopp⟩

/-- A definable pair coloring can remain total with no coded homogeneous set of size a in an
extension satisfying weak pigeonhole exactly when the witnesses for colors and for
failures of homogeneity are concentrated. -/
theorem concentrated_iff_coloring_preservable
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (P : PresentedColoring (n + 1) M) (hP : P.Presents) (a : M) (ha : 2 ≤ a) :
    P.SystemsConcentrated ((modelsFirstOrderISigma_iff 0 M).mp hM.zero) a ↔
      P.HasBadWPHPExtension a := by
  constructor
  · intro hc
    have hcommon := exists_extension_preserving_colorings hM {(P, a)}
      (by intro q hq; have hq' : q = (P, a) := Set.mem_singleton_iff.mp hq; subst q; exact hP)
      (by intro q hq; have hq' : q = (P, a) := Set.mem_singleton_iff.mp hq; subst q; exact ha)
      (by intro q hq; have hq' : q = (P, a) := Set.mem_singleton_iff.mp hq; subst q; exact hc)
      ∅ Set.countable_empty (by intro I hI; simp at hI)
    exact common_bad_extension_implies_individual hcommon (P, a) (Set.mem_singleton _)
  · exact concentrated_of_coloring_preservable hM P hP a

end Pigeonhole_Principle
