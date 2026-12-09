module

public import Pigeonhole_Principle.StarBlockSchemes
public import Pigeonhole_Principle.InjectiveCodedImages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem disjoint_block_hit_count (hI0 : ModelsISigma 0 M ∅)
    (B D X J W : M)
    (hdisjoint : ∀ j < D, ∀ k < D, j ≠ k → ∀ x < B,
      ¬ (bitM (seqAt B X j) x = 1 ∧ bitM (seqAt B X k) x = 1))
    (hhit : ∀ j < D, bitM J j = 1 → ∃ x < B,
      bitM (seqAt B X j) x = 1 ∧ bitM W x = 1) :
    cardMask D J ≤ cardMask B W := by
  let N := cardMask D J
  obtain ⟨e, _he, hentry, hinc⟩ := exists_coded_enumeration hI0 D J N le_rfl
  have hseq : Delta0Function (fun w : Fin 2 → M ↦ seqAt B X (seqAt D e (w 0))) :=
    .seqEntry hI0 (.const B) (.const X) (.seqEntry hI0 (.const D) (.const e) (.var 0))
  have hrel : Delta0Definable (fun w : Fin 2 → M ↦
      w 1 < B ∧ bitM (seqAt B X (seqAt D e (w 0))) (w 1) = 1 ∧ bitM W (w 1) = 1) :=
    ((Delta0Function.var 1).lt (.const B)).and
      (((Delta0Function.bit hI0 hseq (.var 1)).eq (.const 1)).and
        ((Delta0Function.bit hI0 (.const W) (.var 1)).eq (.const 1)))
  obtain ⟨c, _hc, hrow⟩ := hrel.exists_seq_code hI0 B N (by
    intro i hi
    obtain ⟨x, hx, hb, hw⟩ := hhit _ (hentry i hi).1 (hentry i hi).2.1
    exact ⟨x, lt_trans hx (lt_exp2 B), hx, hb, hw⟩)
  apply coded_injective_length_le_cardMask hI0 B W B c N
  · intro i hi
    exact (hrow i hi).1
  · intro i hi
    exact (hrow i hi).2.2
  · intro i hi j hj heq
    have hblocks : seqAt D e i = seqAt D e j := by
      by_contra hne
      apply hdisjoint _ (hentry i hi).1 _ (hentry j hj).1 hne _ (hrow i hi).1
      exact ⟨(hrow i hi).2.1, heq ▸ (hrow j hj).2.1⟩
    rcases lt_trichotomy i j with hlt | heqij | hgt
    · exact (ne_of_lt (hinc i j hlt hj) hblocks).elim
    · exact heqij
    · exact (ne_of_lt (hinc j i hgt hi) hblocks.symm).elim

end Pigeonhole_Principle
