module

public import Pigeonhole_Principle.GeneralRamsey

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem coded_ramsey_pairs_in_mask (hI0 : ModelsISigma 0 M ∅)
    (F : (Fin 2 → M) → M) (hF : Delta0Function F)
    (B W q k : M) (hk : 0 < k) (hcolor : ∀ v, F v < k)
    (hsize : ramseyBound 2 q k ≤ cardMask B W) :
    ∃ i < k, ∃ d < exp2 (B * q),
      (∀ j < q, seqAt B d j < B ∧ bitM W (seqAt B d j) = 1) ∧
      (∀ j l : M, j < l → l < q → seqAt B d j < seqAt B d l) ∧
      ∀ j l : M, j < l → l < q → F ![seqAt B d j, seqAt B d l] = i := by
  let R := ramseyBound 2 q k
  obtain ⟨e, _he, hentry, hinc⟩ := exists_coded_enumeration hI0 B W R hsize
  let G : (Fin 2 → M) → M := fun v ↦ F ![seqAt B e (v 0), seqAt B e (v 1)]
  have hG : Delta0Function G :=
    (hF.comp ![(fun v : Fin 2 → M ↦ seqAt B e (v 0)),
      (fun v : Fin 2 → M ↦ seqAt B e (v 1))]
      (by intro i; fin_cases i <;> exact Delta0Function.seq hI0 (.const B) (.const e) (.var _))).congr
      (fun v ↦ by congr 1; ext i; fin_cases i <;> rfl)
  obtain ⟨i, hi, c, _hc, hcb, hcinc, hchom⟩ :=
    coded_ramsey_general hI0 (by decide : 0 < (2 : ℕ)) G hG q k hk (fun v ↦ hcolor _)
  obtain ⟨d, hd, hds⟩ := exists_composed_coded_sequence hI0 B e R c q
  refine ⟨i, hi, d, hd, ?_, ?_, ?_⟩
  · intro j hj
    rw [hds j hj]
    exact ⟨(hentry _ (hcb j hj)).1, (hentry _ (hcb j hj)).2.1⟩
  · intro j l hjl hl
    rw [hds j (lt_trans hjl hl), hds l hl]
    exact hinc _ _ (hcinc j l hjl hl) (hcb l hl)
  · intro j l hjl hl
    have hmono : StrictMono (![j, l] : Fin 2 → M) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hb : ∀ a : Fin 2, (![j, l] : Fin 2 → M) a < q := by
      intro a
      fin_cases a
      · exact lt_trans hjl hl
      · exact hl
    rw [hds j (lt_trans hjl hl), hds l hl]
    exact hchom ![j, l] hmono hb

end Pigeonhole_Principle
