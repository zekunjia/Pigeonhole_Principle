module

public import Pigeonhole_Principle.PresentedColorings
public import Pigeonhole_Principle.PreservationTheoremResults
public import Pigeonhole_Principle.CodedSubsetSequenceWidths

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

namespace PresentedColoring

def HasBadWPHPExtension (P : PresentedColoring (n + 1) M) (a : M) : Prop :=
  ∃ (N : Type u) (arith : ExpArith N),
    let _ : ExpArith N := arith
    ∃ (e : M → N) (he : IsSigmaElementary (n + 2) e),
      ModelsFirstOrderISigma (n + 1) N ∧ ModelsWPHP (n + 2) N ∧
      (P.map he).Presents ∧ (P.map he).NoHomogeneous (e a)

theorem noHomogeneous_iff_arbitrary_width (hM0 : ModelsISigma 0 M ∅)
    (P : PresentedColoring n M) (a : M) :
    P.NoHomogeneous a ↔
      ¬ ∃ K c : M, ∃ i < 2,
        HomogeneousSubsetSequenceWithWidth P.Rel P.bound P.code a K c i :=
  no_homogeneousSubsetSequence_iff_arbitrary_width hM0 P.Rel P.bound P.code a

end PresentedColoring

def HasCommonBadWPHPExtension
    (requests : Set (PresentedColoring (n + 1) M × M)) (cuts : Set (Set M)) : Prop :=
  ∃ (K : Type u) (arith : ExpArith K),
    let _ : ExpArith K := arith
    ∃ (e : M → K) (he : IsSigmaElementary (n + 2) e),
      Countable K ∧ ModelsFirstOrderISigma (n + 1) K ∧ ModelsWPHP (n + 2) K ∧
      IsCofinalMap e ∧
      (∀ q ∈ requests, (q.1.map he).Presents ∧ (q.1.map he).NoHomogeneous (e q.2)) ∧
      ∀ I ∈ cuts, LeavesCutUnfilled e I

theorem common_bad_extension_implies_individual
    {requests : Set (PresentedColoring (n + 1) M × M)} {cuts : Set (Set M)}
    (h : HasCommonBadWPHPExtension requests cuts) :
    ∀ q ∈ requests, q.1.HasBadWPHPExtension q.2 := by
  obtain ⟨K, arith, e, he, _hc, hK, hW, _hcof, hreq, _hcuts⟩ := h
  let _ : ExpArith K := arith
  intro q hq
  exact ⟨K, arith, e, he, hK, hW, hreq q hq⟩

end Pigeonhole_Principle
