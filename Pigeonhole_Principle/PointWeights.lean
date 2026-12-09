module

public import Pigeonhole_Principle.CodedWeightSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace CodedWeight

variable {M : Type*} [ExpArith M] {B A : M}

def IsPoint (μ : CodedWeight B A) (x₀ : M) : Prop :=
  μ.value x₀ = 1 ∧ ∀ x < B, x ≠ x₀ → μ.value x = 0

theorem IsPoint.owner_eq {μ : CodedWeight B A} {x₀ : M}
    (hpoint : μ.IsPoint x₀) {p : M} (hp : p < μ.copyBound)
    (hbit : bitM μ.copies p = 1) : mUnpair1 p = x₀ := by
  obtain ⟨hx, _, hj⟩ := (μ.copies_spec p hp).mp hbit
  change mUnpair2 p < μ.value (mUnpair1 p) at hj
  by_contra hne
  rw [hpoint.2 _ hx hne] at hj
  exact (not_lt_of_ge zero_le) hj

theorem norm_eq_one_of_point (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) {x₀ : M} (hx : x₀ < B)
    (hmem : bitM A x₀ = 1) (hpoint : μ.IsPoint x₀) : μ.norm = 1 := by
  obtain ⟨H, _, hH, hcard⟩ := μ.fibre_cardinality hI0 x₀ hx hmem
  have heq : μ.norm = cardMask μ.copyBound H := by
    apply cardMask_congr_of_one_iff hI0
    intro p hp
    rw [hH p hp]
    exact ⟨fun hbit ↦ ⟨hbit, hpoint.owner_eq hp hbit⟩, And.left⟩
  exact heq.trans (hcard.trans hpoint.1)

theorem exists_point (hI0 : ModelsISigma 0 M ∅) (B A x₀ : M)
    (hx : x₀ < B) (hmem : bitM A x₀ = 1) :
    ∃ μ : CodedWeight B A, μ.IsPoint x₀ ∧ μ.norm = 1 := by
  classical
  have heq : Delta0Definable (fun v : Fin 2 → M ↦ v 0 = x₀) :=
    (Delta0Function.var 0).eq (.const x₀)
  have hone : Delta0Definable (fun v : Fin 2 → M ↦ v 1 = 1) :=
    (Delta0Function.var 1).eq (.const 1)
  have hzero : Delta0Definable (fun v : Fin 2 → M ↦ v 1 = 0) :=
    (Delta0Function.var 1).eq (.const 0)
  have hgraph := (heq.and hone).or (heq.not.and hzero)
  obtain ⟨c, hc, hs⟩ := hgraph.exists_seq_code hI0 1 B (by
    intro x _
    by_cases hxx : x = x₀
    · refine ⟨1, ?_, Or.inl ⟨hxx, rfl⟩⟩
      rw [exp2_one]
      exact one_lt_two
    · refine ⟨0, exp2_pos 1, Or.inr ⟨hxx, rfl⟩⟩)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  let μ := CodedWeight.ofRow hI0 B A 1 c hc
  have hpoint : μ.IsPoint x₀ := by
    constructor
    · rcases hs x₀ hx with h | h
      · exact h.2
      · exact (h.1 rfl).elim
    · intro x hxb hxx
      rcases hs x hxb with h | h
      · exact (hxx h.1).elim
      · exact h.2
  exact ⟨μ, hpoint, μ.norm_eq_one_of_point hI0 hx hmem hpoint⟩

end CodedWeight

end Pigeonhole_Principle
