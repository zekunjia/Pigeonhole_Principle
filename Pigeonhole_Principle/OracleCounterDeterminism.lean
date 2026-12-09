module

public import Pigeonhole_Principle.OracleCounterActivity
public import Pigeonhole_Principle.OracleCounterActivePaths

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

variable {M : Type*} [ExpArith M] {r n : ℕ} {Z : Set M} {P : Program r n}

theorem RawSegment.unique_prefix (hI0 : ModelsISigma 0 M ∅) {a b b' t t' : M}
    (h : RawSegment Z P a b t) (h' : RawSegment Z P a b' t') :
    ∀ j : M, j ≤ traceLength t → j ≤ traceLength t' → atTime t j = atTime t' j := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ traceLength t → v 0 ≤ traceLength t' → atTime t (v 0) = atTime t' (v 0)) :=
    ((Delta0Function.var 0).le (.const (traceLength t))).imp
      (((Delta0Function.var 0).le (.const (traceLength t'))).imp
        ((Delta0Function.seq hI0 (.const (traceWidth t)) (.const (traceData t)) (.var 0)).eq
          (.seq hI0 (.const (traceWidth t')) (.const (traceData t')) (.var 0))))
  apply hp.induction hI0
  · intro _ _
    exact h.2.1.trans h'.2.1.symm
  · intro j hj hjt hjt'
    have ht := add_one_le_iff.mp hjt
    have ht' := add_one_le_iff.mp hjt'
    change j ≤ traceLength t → j ≤ traceLength t' → atTime t j = atTime t' j at hj
    have hs := h.2.2.2 j ht
    rw [hj ht.le ht'.le] at hs
    exact hs.deterministic hI0 (h'.2.2.2 j ht')

theorem RawSegment.endpoint_eq_of_halted (hI0 : ModelsISigma 0 M ∅) {a b b' t t' : M}
    (h : RawSegment Z P a b t) (h' : RawSegment Z P a b' t')
    (hb : mUnpair1 b = 0) (hb' : mUnpair1 b' = 0) : b = b' := by
  suffices H : ∀ {a b b' t t' : M}, RawSegment Z P a b t → RawSegment Z P a b' t' →
      mUnpair1 b = 0 → traceLength t ≤ traceLength t' → b = b' by
    rcases le_total (traceLength t) (traceLength t') with hle | hle
    · exact H h h' hb hle
    · exact (H h' h hb' hle).symm
  intro a b b' t t' h h' hb hle
  have hp := h.unique_prefix hI0 h' (traceLength t) le_rfl hle
  have hz : mUnpair1 (atTime t' (traceLength t)) = 0 := by
    rw [← hp, h.2.2.1]
    exact hb
  have htail := h'.halted_tail hI0 hz (traceLength t') hle le_rfl
  exact h.2.2.1.symm.trans (hp.trans (htail.symm.trans h'.2.2.1))

theorem Reaches.halted_unique (hI0 : ModelsISigma 0 M ∅)
    {a b b' : Configuration r n M} (h : Reaches Z P a b) (h' : Reaches Z P a b')
    (hb : b.pc = 0) (hb' : b'.pc = 0) : b = b' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  apply encode_injective hI0
  exact ht.endpoint_eq_of_halted hI0 ht'
    (by simp [encode, mUnpair1_mPair hI0, hb])
    (by simp [encode, mUnpair1_mPair hI0, hb'])

theorem ActiveSegment.length_le_of_halted (hI0 : ModelsISigma 0 M ∅)
    {a b b' : Configuration r n M} {t t' : M}
    (h : ActiveSegment Z P a b t) (h' : Segment Z P a b' t') (hb' : b'.pc = 0) :
    traceLength t ≤ traceLength t' := by
  by_contra hn
  have hlt : traceLength t' < traceLength t := lt_of_not_ge hn
  have hp := h.1.unique_prefix hI0 h' (traceLength t') hlt.le le_rfl
  apply h.2 (traceLength t') hlt
  rw [hp, h'.2.2.1]
  simp [encode, mUnpair1_mPair hI0, hb']

theorem exists_segment_single_exact (hI0 : ModelsISigma 0 M ∅)
    {a b : Configuration r n M} (h : Step Z P a b) :
    ∃ t : M, traceLength t = 1 ∧ Segment Z P a b t := by
  classical
  let F : M → M := fun j ↦ if j = 0 then encode a else encode b
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    .ite ((Delta0Function.var 0).eq (.const 0)) (.const _) (.const _)
  apply exists_rawSegment_of_path hI0 hF (encode a + encode b) 1
  · intro j _
    dsimp only [F]
    split_ifs
    · exact lt_of_le_of_lt le_self_add (lt_exp2 _)
    · exact lt_of_le_of_lt le_add_self (lt_exp2 _)
  · simp [F]
  · simp [F]
  · intro j hj
    have hj0 : j = 0 := le_antisymm
      (lt_add_one_iff.mp (by simpa only [zero_add] using hj)) zero_le
    simpa [F, hj0] using (encodedStep_encode hI0 Z P a b).mpr h

end Pigeonhole_Principle.OracleCounter
