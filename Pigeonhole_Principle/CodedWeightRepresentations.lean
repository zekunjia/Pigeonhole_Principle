module

public import Pigeonhole_Principle.CodedWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

structure CodedWeightGraph (B A : M) where
  rangeBound : M
  graph : M
  graph_lt : graph < exp2 (pairIndexBound (B + rangeBound))
  support : ∀ p < pairIndexBound (B + rangeBound),
    bitM graph p = 1 →
      mUnpair1 p < B ∧ bitM A (mUnpair1 p) = 1 ∧ mUnpair2 p < rangeBound
  total : ∀ x < B, bitM A x = 1 →
    ∃ y < rangeBound, bitM graph (mPair x y) = 1
  single_valued : ∀ x < B, bitM A x = 1 →
    ∀ y < rangeBound, ∀ z < rangeBound,
      bitM graph (mPair x y) = 1 → bitM graph (mPair x z) = 1 → y = z

namespace CodedWeightGraph

variable {B A : M}

theorem exists_row (hI0 : ModelsISigma 0 M ∅) (G : CodedWeightGraph B A) :
    ∃ c < exp2 (G.rangeBound * B),
      (∀ x < B, bitM A x = 1 →
        seqAt G.rangeBound c x < G.rangeBound ∧
          bitM G.graph (mPair x (seqAt G.rangeBound c x)) = 1) ∧
      (∀ x < B, bitM A x ≠ 1 → seqAt G.rangeBound c x = 0) := by
  let R : (Fin 2 → M) → Prop := fun v ↦
    (bitM A (v 0) = 1 ∧ v 1 < G.rangeBound ∧
      bitM G.graph (mPair (v 0) (v 1)) = 1) ∨
    (bitM A (v 0) ≠ 1 ∧ v 1 = 0)
  have hm : Delta0Definable (fun v : Fin 2 → M ↦ bitM A (v 0) = 1) :=
    (Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1)
  have hg : Delta0Definable (fun v : Fin 2 → M ↦
      bitM G.graph (mPair (v 0) (v 1)) = 1) :=
    (Delta0Function.bit hI0 (.const G.graph)
      (Delta0Function.pair hI0 (.var 0) (.var 1))).eq (.const 1)
  have hR : Delta0Definable R :=
    (hm.and (((Delta0Function.var 1).lt (.const G.rangeBound)).and hg)).or
      (hm.not.and ((Delta0Function.var 1).eq (.const 0)))
  obtain ⟨c, hc, hs⟩ := hR.exists_seq_code hI0 G.rangeBound B (fun x hx ↦ by
    classical
    by_cases hm : bitM A x = 1
    · obtain ⟨y, hy, hg⟩ := G.total x hx hm
      exact ⟨y, lt_trans hy (ExpArith.lt_exp2 _), Or.inl ⟨hm, hy, hg⟩⟩
    · exact ⟨0, ExpArith.exp2_pos _, Or.inr ⟨hm, rfl⟩⟩)
  refine ⟨c, hc, ?_, ?_⟩
  · intro x hx hm
    rcases hs x hx with h | h
    · exact h.2
    · exact (h.1 hm).elim
  · intro x hx hm
    rcases hs x hx with h | h
    · exact (hm h.1).elim
    · exact h.2

theorem exists_weight (hI0 : ModelsISigma 0 M ∅) (G : CodedWeightGraph B A) :
    ∃ μ : CodedWeight B A,
      (∀ x < B, bitM A x = 1 → μ.value x < G.rangeBound) ∧
      (∀ x < B, bitM A x = 1 → ∀ y < G.rangeBound,
        bitM G.graph (mPair x y) = 1 ↔ μ.value x = y) ∧
      (∀ x < B, bitM A x ≠ 1 → μ.value x = 0) := by
  obtain ⟨c, hc, hs, hz⟩ := G.exists_row hI0
  let μ := CodedWeight.ofRow hI0 B A G.rangeBound c hc
  refine ⟨μ, fun x hx hm ↦ (hs x hx hm).1, ?_, hz⟩
  intro x hx hm y hy
  constructor
  · intro hg
    exact G.single_valued x hx hm (μ.value x) (hs x hx hm).1 y hy
      (hs x hx hm).2 hg
  · intro heq
    rw [← heq]
    exact (hs x hx hm).2

end CodedWeightGraph

namespace CodedWeight

variable {B A : M}

theorem exists_graph (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A) :
    ∃ G : CodedWeightGraph B A,
      G.rangeBound = exp2 μ.width ∧
      ∀ x < B, bitM A x = 1 → ∀ y < G.rangeBound,
        bitM G.graph (mPair x y) = 1 ↔ μ.value x = y := by
  let L := weightCopyBound B μ.width
  let P : (Fin 1 → M) → Prop := fun v ↦
    mUnpair1 (v 0) < B ∧ bitM A (mUnpair1 (v 0)) = 1 ∧
      seqAt μ.width μ.row (mUnpair1 (v 0)) = mUnpair2 (v 0)
  have hP : Delta0Definable P :=
    ((Delta0Function.unpair1 hI0).lt (.const B)).and
      (((Delta0Function.bit hI0 (.const A) (Delta0Function.unpair1 hI0)).eq
        (.const 1)).and
      ((Delta0Function.seq hI0 (.const μ.width) (.const μ.row)
        (Delta0Function.unpair1 hI0)).eq (Delta0Function.unpair2 hI0)))
  obtain ⟨D, hD, hs⟩ := hP.exists_bitmask hI0 L
  have hpair (x y : M) (hx : x < B) (hy : y < exp2 μ.width) :
      bitM D (mPair x y) = 1 ↔
        x < B ∧ bitM A x = 1 ∧ μ.value x = y := by
    have hp : mPair x y < L := mPair_lt_weightCopyBound hI0 hx hy
    simpa only [P, Matrix.cons_val_zero, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, value] using hs (mPair x y) hp
  let G : CodedWeightGraph B A := {
    rangeBound := exp2 μ.width
    graph := D
    graph_lt := hD
    support := by
      intro p hp hm
      obtain ⟨hx, hm, heq⟩ := (hs p hp).mp hm
      refine ⟨hx, hm, ?_⟩
      change μ.value (mUnpair1 p) = mUnpair2 p at heq
      rw [← heq]
      exact μ.value_lt hI0 _
    total := by
      intro x hx hm
      exact ⟨μ.value x, μ.value_lt hI0 x,
        (hpair x (μ.value x) hx (μ.value_lt hI0 x)).mpr ⟨hx, hm, rfl⟩⟩
    single_valued := by
      intro x hx hm y hy z hz hDy hDz
      exact ((hpair x y hx hy).mp hDy).2.2.symm.trans
        ((hpair x z hx hz).mp hDz).2.2 }
  refine ⟨G, rfl, ?_⟩
  intro x hx hm y hy
  exact (hpair x y hx hy).trans ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hm, h⟩⟩

end CodedWeight

end Pigeonhole_Principle
