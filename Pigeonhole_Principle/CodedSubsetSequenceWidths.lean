module

public import Pigeonhole_Principle.CodedSubsetHomogeneity
public import Pigeonhole_Principle.FunctionTabulation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def HomogeneousSubsetSequenceWithWidth
    (R : M → M → M → Prop) (B A a K c i : M) : Prop :=
  c < exp2 (K * a) ∧
    (∀ j < a, seqAt K c j < B ∧ bitM A (seqAt K c j) = 1) ∧
    (∀ j l : M, j < l → l < a → seqAt K c j < seqAt K c l) ∧
    ∀ j l : M, j < l → l < a → R (seqAt K c j) (seqAt K c l) i

theorem HomogeneousSubsetSequenceWithWidth.exists_canonical
    (hI0 : ModelsISigma 0 M ∅) {R : M → M → M → Prop} {B A a K c i : M}
    (h : HomogeneousSubsetSequenceWithWidth R B A a K c i) :
    ∃ d : M, HomogeneousSubsetSequence R B A a d i := by
  obtain ⟨_, hbound, hinc, hhom⟩ := h
  have hf : Delta0Function (fun w : Fin 1 → M ↦ seqAt K c (w 0)) :=
    .seq hI0 (.const K) (.const c) (.var 0)
  obtain ⟨d, hd, hs⟩ := hf.exists_seq_code hI0 B a
    (fun x hx ↦ lt_trans (hbound x hx).1 (lt_exp2 B))
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · intro j hj
    rw [hs j hj]
    exact hbound j hj
  · intro j l hjl hl
    rw [hs j (lt_trans hjl hl), hs l hl]
    exact hinc j l hjl hl
  · intro j l hjl hl
    rw [hs j (lt_trans hjl hl), hs l hl]
    exact hhom j l hjl hl

theorem homogeneousSubsetSequence_iff_arbitrary_width
    (hI0 : ModelsISigma 0 M ∅) (R : M → M → M → Prop) (B A a i : M) :
    (∃ c : M, HomogeneousSubsetSequence R B A a c i) ↔
      ∃ K c : M, HomogeneousSubsetSequenceWithWidth R B A a K c i := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨B, c, hc⟩
  · rintro ⟨K, c, hc⟩
    exact hc.exists_canonical hI0

theorem no_homogeneousSubsetSequence_iff_arbitrary_width
    (hI0 : ModelsISigma 0 M ∅) (R : M → M → M → Prop) (B A a : M) :
    (¬ ∃ c : M, ∃ i < 2, HomogeneousSubsetSequence R B A a c i) ↔
      ¬ ∃ K c : M, ∃ i < 2, HomogeneousSubsetSequenceWithWidth R B A a K c i := by
  constructor
  · intro h
    rintro ⟨K, c, i, hi, hc⟩
    obtain ⟨d, hd⟩ := hc.exists_canonical hI0
    exact h ⟨d, i, hi, hd⟩
  · intro h
    rintro ⟨c, i, hi, hc⟩
    exact h ⟨B, c, i, hi, hc⟩

end Pigeonhole_Principle
