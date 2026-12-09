module

public import Pigeonhole_Principle.CertificatePredicates
public import Pigeonhole_Principle.BinaryPrefixSubcovers

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

theorem exists_certified_prefixFree_subcover (hI0 : ModelsISigma 0 M ∅)
    {R : OracleFormula 3} {Z : Set M} {e i B C : M}
    (hC : ∀ j < B, bitM C j = 1 →
      Valid (mUnpair1 j) ∧ Holds R Z e i (mUnpair1 j) (mUnpair2 j)) :
    ∃ c w k : M, IsPrefixFreeList B c k ∧ w < exp2 (B * k) ∧
      (∀ h < k, Holds R Z e i (seqAt B c h) (seqAt B w h)) ∧
      (∀ h < k, seqAt B c h < B) ∧
      (∀ j < B, bitM C j = 1 → ∃ h < k, Prefix (seqAt B c h) (mUnpair1 j)) := by
  have hS : Delta0Definable (fun v : Fin 1 → M ↦
      ∃ j < B, bitM C j = 1 ∧ mUnpair1 j = v 0) :=
    (((Delta0Function.bit hI0 (.const C) (.var 1)).eq (.const 1)).and
      ((Delta0Function.unpairLeft hI0 (.var 1)).eq (.var 0))).bounded_ex (.const B)
  obtain ⟨S, _hSbound, hSbits⟩ := hS.exists_bitmask hI0 B
  have hvalid : ∀ σ < B, bitM S σ = 1 → Valid σ := by
    intro σ hσ hSσ
    obtain ⟨j, hj, hCj, heq⟩ := (hSbits σ hσ).mp hSσ
    change mUnpair1 j = σ at heq
    exact heq ▸ (hC j hj hCj).1
  obtain ⟨c, k, hfree, hentries, hcover⟩ := prefixFree_subcover_sequence hI0 B S hvalid
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      v 1 < B ∧ bitM C (v 1) = 1 ∧ mUnpair1 (v 1) = seqAt B c (v 0)) :=
    ((Delta0Function.var 1).lt (.const B)).and
      (((Delta0Function.bit hI0 (.const C) (.var 1)).eq (.const 1)).and
        ((Delta0Function.unpairLeft hI0 (.var 1)).eq (.seq hI0 (.const B) (.const c) (.var 0))))
  obtain ⟨q, _hq, hqs⟩ := hp.exists_seq_code hI0 B k (by
    intro h hh
    obtain ⟨j, hj, hCj, heq⟩ := (hSbits _ (hentries h hh).1).mp (hentries h hh).2
    exact ⟨j, lt_trans hj (lt_exp2 B), hj, hCj, heq⟩)
  have hw : Delta0Function (fun v : Fin 1 → M ↦ mUnpair2 (seqAt B q (v 0))) :=
    .unpairRight hI0 (.seq hI0 (.const B) (.const q) (.var 0))
  obtain ⟨w, hwbound, hws⟩ := hw.exists_seq_code hI0 B k (by
    intro h hh
    exact lt_of_le_of_lt (mUnpair2_le hI0 _) (lt_trans (hqs h hh).1 (lt_exp2 B)))
  refine ⟨c, w, k, hfree, hwbound, ?_, fun h hh ↦ (hentries h hh).1, ?_⟩
  · intro h hh
    have hc : Holds R Z e i (mUnpair1 (seqAt B q h)) (mUnpair2 (seqAt B q h)) :=
      (hC _ (hqs h hh).1 (hqs h hh).2.1).2
    have heq : mUnpair1 (seqAt B q h) = seqAt B c h := (hqs h hh).2.2
    have hwseq : seqAt B w h = mUnpair2 (seqAt B q h) := hws h hh
    simpa only [heq, hwseq] using hc
  · intro j hj hCj
    have hσ : mUnpair1 j < B := lt_of_le_of_lt (mUnpair1_le hI0 j) hj
    exact hcover _ hσ ((hSbits _ hσ).mpr ⟨j, hj, hCj, rfl⟩)

end Pigeonhole_Principle.Certificate
