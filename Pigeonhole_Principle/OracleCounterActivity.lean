module

public import Pigeonhole_Principle.OracleCounterIteration

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

variable {M : Type*} [ExpArith M] {r n : ℕ} {Z : Set M} {P : Program r n}

theorem EncodedStep.deterministic (hI0 : ModelsISigma 0 M ∅) {a b c : M}
    (h : EncodedStep Z P a b) (h' : EncodedStep Z P a c) : b = c := by
  obtain ⟨v, hv, hb⟩ := h
  obtain ⟨v', hv', hc⟩ := h'
  have he : v = v' := encode_injective hI0 (hv.trans hv'.symm)
  exact hb.symm.trans (he ▸ hc)

theorem EncodedStep.halted (hI0 : ModelsISigma 0 M ∅) {a b : M}
    (h : EncodedStep Z P a b) (ha : mUnpair1 a = 0) : b = a := by
  obtain ⟨c, hc, hb⟩ := h
  have hpc : c.pc = 0 := by
    apply Fin.ext
    apply Nat.cast_injective (R := M)
    simpa only [← hc, encode, mUnpair1_mPair hI0, Fin.val_zero, Nat.cast_zero] using ha
  have hn : next Z P c = c := by
    rcases c with ⟨q, regs⟩
    change q = 0 at hpc
    subst q
    exact next_zero Z P regs
  rw [hn, hc] at hb
  exact hb.symm

theorem RawSegment.halted_tail (hI0 : ModelsISigma 0 M ∅) {a b t k : M}
    (h : RawSegment Z P a b t) (hk : mUnpair1 (atTime t k) = 0) :
    ∀ j : M, k ≤ j → j ≤ traceLength t → atTime t j = atTime t k := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      k ≤ v 0 → v 0 ≤ traceLength t → atTime t (v 0) = atTime t k) :=
    ((Delta0Function.const k).le (.var 0)).imp
      (((Delta0Function.var 0).le (.const (traceLength t))).imp
        ((Delta0Function.seq hI0 (.const (traceWidth t)) (.const (traceData t)) (.var 0)).eq
          (.const (atTime t k))))
  apply hp.induction hI0
  · intro hk0 _
    have hk' : k = 0 := le_antisymm hk0 zero_le
    rw [hk']
    rfl
  · intro j hj hkj hjN
    change k ≤ j → j ≤ traceLength t → atTime t j = atTime t k at hj
    by_cases hkj' : k ≤ j
    · have hjlt : j < traceLength t := add_one_le_iff.mp hjN
      have he := hj hkj' hjlt.le
      have hzero : mUnpair1 (atTime t j) = 0 := by rw [he]; exact hk
      exact ((h.2.2.2 j hjlt).halted hI0 hzero).trans he
    · have he : k = j + 1 := le_antisymm hkj (add_one_le_iff.mpr (lt_of_not_ge hkj'))
      rw [he]
      rfl

theorem Segment.active_of_final_nonzero (hI0 : ModelsISigma 0 M ∅)
    {a b : Configuration r n M} {t : M} (h : Segment Z P a b t) (hb : b.pc ≠ 0) :
    ∀ j ≤ traceLength t, mUnpair1 (atTime t j) ≠ 0 := by
  intro j hj hj0
  have he := h.halted_tail hI0 hj0 (traceLength t) hj le_rfl
  have hz : mUnpair1 (encode b) = 0 := by rw [← h.2.2.1, he]; exact hj0
  apply hb
  apply Fin.ext
  apply Nat.cast_injective (R := M)
  simpa only [encode, mUnpair1_mPair hI0, Fin.val_zero, Nat.cast_zero] using hz

end Pigeonhole_Principle.OracleCounter
