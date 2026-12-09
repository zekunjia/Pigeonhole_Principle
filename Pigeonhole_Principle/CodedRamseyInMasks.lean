module

public import Pigeonhole_Principle.GeneralRamsey

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem coded_ramsey_in_mask (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 0 < r)
    (F : (Fin r → M) → M) (hF : Delta0Function F) (B W q k : M)
    (hk : 0 < k) (hcolor : ∀ v, F v < k)
    (hsize : ramseyBound r q k ≤ cardMask B W) :
    ∃ i < k, ∃ d, CodedHomogeneousSequence r F B q d i ∧
      ∀ j < q, bitM W (seqAt B d j) = 1 := by
  let R := ramseyBound r q k
  obtain ⟨e, _he, hentry, hinc⟩ := exists_coded_enumeration hI0 B W R hsize
  let G : (Fin r → M) → M := fun v ↦ F (fun j ↦ seqAt B e (v j))
  have hG : Delta0Function G := hF.comp
    (fun j v ↦ seqAt B e (v j))
    (fun j ↦ Delta0Function.seq hI0 (.const B) (.const e) (.var j))
  obtain ⟨i, hi, c, _hc, hcb, hcinc, hchom⟩ :=
    coded_ramsey_general hI0 hr G hG q k hk (fun v ↦ hcolor _)
  obtain ⟨d, hd, hds⟩ := exists_composed_coded_sequence hI0 B e R c q
  refine ⟨i, hi, d, ⟨hd, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [hds j hj]
    exact (hentry _ (hcb j hj)).1
  · intro j l hjl hl
    rw [hds j (lt_trans hjl hl), hds l hl]
    exact hinc _ _ (hcinc j l hjl hl) (hcb l hl)
  · intro v hv hvb
    have ht : (fun j ↦ seqAt B d (v j)) =
        (fun j ↦ seqAt B e (seqAt R c (v j))) := by
      funext j
      exact hds (v j) (hvb j)
    rw [ht]
    exact hchom v hv hvb
  · intro j hj
    rw [hds j hj]
    exact (hentry _ (hcb j hj)).2.1

end Pigeonhole_Principle
