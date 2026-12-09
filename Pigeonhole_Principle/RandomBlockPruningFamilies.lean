module

public import Pigeonhole_Principle.RandomBlockPruning
public import Pigeonhole_Principle.BinaryCylinderSums

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_incidence_column_families (hI0 : ModelsISigma 0 M ∅)
    (I : M) (V G : M → M)
    (hV : Delta0Function (fun v : Fin 1 → M ↦ V (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0))) :
    ∃ C : (Fin 2 → M) → M, Delta0Function C ∧
      (∀ e, C e < exp2 I) ∧
      ∀ x l i, i < I → bitM (C ![x, l]) i = bitM (V x) i * bitM (G i) l := by
  have hp : Delta0Definable (fun v : Fin 3 → M ↦
      bitM (V (v 0)) (v 2) = 1 ∧ bitM (G (v 2)) (v 1) = 1) :=
    ((Delta0Function.bit hI0 (hV.onVar 0) (.var 2)).eq (.const 1)).and
      ((Delta0Function.bit hI0 (hG.onVar 2) (.var 1)).eq (.const 1))
  obtain ⟨C, hC, hCb, hCbits⟩ := hp.exists_bitmask_function hI0 I
  refine ⟨C, hC, hCb, fun x l i hi ↦ ?_⟩
  have hh : bitM (C ![x, l]) i = 1 ↔
      bitM (V x) i = 1 ∧ bitM (G i) l = 1 := by
    exact hCbits ![x, l] i hi
  rcases bitM_eq_zero_or_one hI0 (C ![x, l]) i with hC0 | hC1 <;>
    rcases bitM_eq_zero_or_one hI0 (V x) i with hV0 | hV1 <;>
    rcases bitM_eq_zero_or_one hI0 (G i) l with hG0 | hG1 <;> simp_all

theorem exists_predecessor_bad_family (hI0 : ModelsISigma 0 M ∅)
    (I S m : M) (V G : M → M)
    (hV : Delta0Function (fun v : Fin 1 → M ↦ V (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hrows : ∀ x i, i < I → bitM (V x) i = 1 → cardMask S (G i) ≤ m) :
    ∃ B : M → M, Delta0Function (fun v : Fin 1 → M ↦ B (v 0)) ∧
      (∀ x, B x < exp2 S) ∧ (∀ x, cardMask S (B x) ≤ 2 * m) ∧
      ∀ x l, l < S → bitM (B x) l ≠ 1 →
        ∃ E < exp2 I, cardMask I (V x) ≤ 2 * cardMask I E ∧
          ∀ i < I, bitM E i = 1 ↔ bitM (V x) i = 1 ∧ bitM (G i) l ≠ 1 := by
  obtain ⟨C, hC, _hCb, hCbits⟩ := exists_incidence_column_families hI0 I V G hV hG
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      cardMask I (V (v 0)) < 2 * cardMask I (C v)) :=
    (Delta0Function.card hI0 (.const I) (hV.onVar 0)).lt
      ((Delta0Function.const 2).mul (.card hI0 (.const I) hC))
  obtain ⟨B, hB, hBb, hBbits⟩ := hp.exists_bitmask_function hI0 S
  have hbits (x l : M) (hl : l < S) : bitM (B ![x]) l = 1 ↔
      cardMask I (V x) < 2 * cardMask I (C ![x, l]) := by
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hBbits ![x] l hl
  have hcard (x : M) : cardMask S (B ![x]) ≤ 2 * m := by
    by_cases hpos : 0 < cardMask I (V x)
    · exact majority_label_card_bound hI0 I (V x) S m (B ![x]) G (fun l ↦ C ![x, l])
        hG (hC.binary_comp (.const x) (.var 0)) (hCbits x) hpos (hrows x)
        (fun l hl hb ↦ ((hbits x l hl).mp hb).le)
    · have hz : cardMask I (V x) = 0 := le_antisymm (not_lt.mp hpos) zero_le
      have hcz (l : M) : cardMask I (C ![x, l]) = 0 := by
        have hs : MaskSubset I (C ![x, l]) (V x) := by
          intro i hi hCi
          rcases bitM_eq_zero_or_one hI0 (V x) i with hi0 | hi1
          · have he := hCbits x l i hi
            rw [hCi, hi0, zero_mul] at he
            exact (one_ne_zero he).elim
          · exact hi1
        exact le_antisymm (by simpa only [hz] using hs.card_le hI0) zero_le
      have hBz : cardMask S (B ![x]) = 0 :=
        BinaryString.cardMask_eq_zero_of_no_bits hI0 (fun l hl hb ↦ by
          have hh := (hbits x l hl).mp hb
          rw [hz, hcz l, mul_zero] at hh
          exact (lt_irrefl _ hh).elim)
      rw [hBz]
      exact zero_le
  refine ⟨fun x ↦ B ![x], ?_, fun x ↦ hBb ![x], hcard, ?_⟩
  · exact hB.congr fun v ↦ congrArg B (by ext j; fin_cases j; rfl)
  · intro x l hl hBl
    have hh : 2 * cardMask I (C ![x, l]) ≤ cardMask I (V x) :=
      not_lt.mp (fun hn ↦ hBl ((hbits x l hl).mpr hn))
    exact exists_half_children_of_nonmajority hI0 I (V x) l G hG (C ![x, l])
      (fun i hi ↦ hCbits x l i hi) hh

end Pigeonhole_Principle.RandomBlock
