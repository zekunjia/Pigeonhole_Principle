module

public import Pigeonhole_Principle.WitnessSystemCoding
public import Pigeonhole_Principle.UnpairDefinability
public import Pigeonhole_Principle.FunctionTabulation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem stage_card_le_of_witness_injection (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) (g : M → M)
    (hg : Delta0Function (fun v : Fin 1 → M ↦ g (v 0))) (h : M)
    (hbound : ∀ x, S.Mem x → ∀ z, S.Rel x z → g z < h)
    (hinj : ∀ x, S.Mem x → ∀ x', S.Mem x' → ∀ z z',
      S.Rel x z → S.Rel x' z' → g z = g z' → x = x')
    {W D : M} (hD : S.IsStage W D) : cardMask S.bound D ≤ h := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  by_contra hnot
  have hlen : h + 1 ≤ cardMask S.bound D := add_one_le_iff.mpr (lt_of_not_ge hnot)
  obtain ⟨e, _he, helem, hinc⟩ := exists_coded_enumeration hI0 S.bound D (h + 1) hlen
  have hmem (i : M) (hi : i < h + 1) : S.Mem (seqAt S.bound e i) :=
    ⟨(helem i hi).1, ((hD.2 _ (helem i hi).1).mp (helem i hi).2.1).1⟩
  have hp : PiDefinable n (fun v : Fin 2 → M ↦
      S.Rel (seqAt S.bound e (v 0)) (v 1) ∧ v 1 < W) := by
    have hs := S.pi_relation.comp
      ![fun v : Fin 2 → M ↦ seqAt S.bound e (v 0), fun v ↦ v 1]
      (by intro i; fin_cases i
          · exact Delta0Function.seq hI0 (.const S.bound) (.const e) (.var 0)
          · exact Delta0Function.var 1)
    exact (hs.and_delta0 ((Delta0Function.var 1).lt (.const W))).congr
      (fun _ ↦ Iff.rfl)
  obtain ⟨c, _hc, hcgood⟩ := hp.exists_seq_code hI W (h + 1) (by
    intro i hi
    obtain ⟨z, hz, hrel⟩ := ((hD.2 _ (helem i hi).1).mp (helem i hi).2.1).2
    exact ⟨z, lt_trans hz (lt_exp2 W), hrel, hz⟩)
  have houtput : Delta0Function (fun v : Fin 1 → M ↦ g (seqAt W c (v 0))) :=
    (hg.comp ![fun v : Fin 1 → M ↦ seqAt W c (v 0)]
      (by intro i; fin_cases i; exact Delta0Function.seq hI0 (.const W) (.const c) (.var 0))).congr
      (fun _ ↦ rfl)
  have hout (i : M) (hi : i < h + 1) : g (seqAt W c i) < h :=
    hbound _ (hmem i hi) _ (hcgood i hi).1
  obtain ⟨d, _hd, hdgood⟩ := houtput.exists_seq_code hI0 h (h + 1)
    (fun i hi ↦ lt_trans (hout i hi) (lt_exp2 h))
  obtain ⟨i, j, hij, hj, heq⟩ := pigeonhole_seqAt_of_isigma0 hI0
    (K := h) (c := d) (b := h) (fun i hi ↦ by rw [hdgood i hi]; exact hout i hi)
  have hi : i < h + 1 := lt_trans hij hj
  have hsame : g (seqAt W c i) = g (seqAt W c j) := by
    simpa only [hdgood i hi, hdgood j hj, Matrix.cons_val_zero] using heq
  have hsameX := hinj _ (hmem i hi) _ (hmem j hj) _ _
    (hcgood i hi).1 (hcgood j hj).1 hsame
  exact (ne_of_lt (hinc i j hij hj)) hsameX

end Pigeonhole_Principle
