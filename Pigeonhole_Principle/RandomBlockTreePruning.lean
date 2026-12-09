module

public import Pigeonhole_Principle.RandomBlockPruningFamilies

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

def PrunesAvoiding : (d : ℕ) → (Fin d → M) →
    (Fin d → M → M) → (Fin d → M → M) → M → M → (M → M) → Prop
  | 0, _, _, _, x, l, G => bitM (G x) l ≠ 1
  | d + 1, I, V, P, x, l, G =>
      P 0 x < exp2 (I 0) ∧ cardMask (I 0) (V 0 x) ≤ 2 * cardMask (I 0) (P 0 x) ∧
      ∀ i < I 0, bitM (P 0 x) i = 1 → bitM (V 0 x) i = 1 ∧
        PrunesAvoiding d (fun j ↦ I j.succ) (fun j ↦ V j.succ)
          (fun j ↦ P j.succ) i l G

theorem exists_tree_bad_family (hI0 : ModelsISigma 0 M ∅)
    (d : ℕ) (I : Fin d → M) (V : Fin d → M → M)
    (hV : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ V j (v 0)))
    (S m : M) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGbound : ∀ x, cardMask S (G x) ≤ m) :
    ∃ B : M → M, Delta0Function (fun v : Fin 1 → M ↦ B (v 0)) ∧
      (∀ x, cardMask S (B x) ≤ (2 : M) ^ d * m) ∧
      ∀ l < S, ∃ P : Fin d → M → M,
        (∀ j, Delta0Function (fun v : Fin 1 → M ↦ P j (v 0))) ∧
        ∀ x, bitM (B x) l ≠ 1 → PrunesAvoiding d I V P x l G := by
  induction d with
  | zero =>
    refine ⟨G, hG, fun x ↦ ?_, fun l _hl ↦ ⟨Fin.elim0, fun j ↦ j.elim0, ?_⟩⟩
    · simpa only [pow_zero, one_mul] using hGbound x
    · exact fun _ hx ↦ hx
  | succ d ih =>
    obtain ⟨Bt, hBt, hBtcard, hBtprune⟩ := ih (fun j ↦ I j.succ)
      (fun j ↦ V j.succ) (fun j ↦ hV j.succ)
    obtain ⟨B, hB, _hBb, hBcard, hBprune⟩ :=
      exists_predecessor_bad_family hI0 (I 0) S ((2 : M) ^ d * m) (V 0) Bt
        (hV 0) hBt (fun _ i _ _ ↦ hBtcard i)
    refine ⟨B, hB, fun x ↦ ?_, fun l hl ↦ ?_⟩
    · calc
        cardMask S (B x) ≤ 2 * (2 ^ d * m) := hBcard x
        _ = 2 ^ (d + 1) * m := by rw [pow_succ]; ring
    · obtain ⟨Pt, hPt, hPtgood⟩ := hBtprune l hl
      have hp : Delta0Definable (fun v : Fin 2 → M ↦
          bitM (V 0 (v 0)) (v 1) = 1 ∧ bitM (Bt (v 1)) l ≠ 1) :=
        ((Delta0Function.bit hI0 ((hV 0).onVar 0) (.var 1)).eq (.const 1)).and
          (((Delta0Function.bit hI0 (hBt.onVar 1) (.const l)).eq (.const 1)).not)
      obtain ⟨E, hE, hEb, hEbits⟩ := hp.exists_bitmask_function hI0 (I 0)
      let E0 : M → M := fun x ↦ E ![x]
      have hE0 : Delta0Function (fun v : Fin 1 → M ↦ E0 (v 0)) :=
        hE.congr fun v ↦ congrArg E (by ext j; fin_cases j; rfl)
      have hbits (x i : M) (hi : i < I 0) : bitM (E0 x) i = 1 ↔
          bitM (V 0 x) i = 1 ∧ bitM (Bt i) l ≠ 1 := by
        simpa only [E0, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
          Matrix.cons_val_zero, Matrix.cons_val_one] using hEbits ![x] i hi
      refine ⟨Fin.cons E0 Pt, ?_, fun x hx ↦ ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact hE0
        | succ j => exact hPt j
      · obtain ⟨D, _hD, hDcard, hDbits⟩ := hBprune x l hl hx
        have hcardEq : cardMask (I 0) D = cardMask (I 0) (E0 x) := by
          apply cardMask_congr hI0
          intro i hi
          apply bitM_eq_of_one_iff hI0
          exact (hDbits i hi).trans (hbits x i hi).symm
        refine ⟨hEb ![x], by simpa only [hcardEq, Fin.cons_zero] using hDcard, ?_⟩
        intro i hi hEi
        obtain ⟨hVi, hBti⟩ := (hbits x i hi).mp hEi
        exact ⟨hVi, hPtgood i hBti⟩

theorem exists_pruned_tree_avoiding_label (hI0 : ModelsISigma 0 M ∅)
    (d : ℕ) (I : Fin d → M) (V : Fin d → M → M)
    (hV : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ V j (v 0)))
    (S m x : M) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGbound : ∀ a, cardMask S (G a) ≤ m)
    (hsmall : (2 : M) ^ d * m < S) :
    ∃ l < S, ∃ P : Fin d → M → M,
      (∀ j, Delta0Function (fun v : Fin 1 → M ↦ P j (v 0))) ∧
      PrunesAvoiding d I V P x l G := by
  classical
  obtain ⟨B, _hB, hBcard, hBprune⟩ := exists_tree_bad_family hI0 d I V hV S m G hG hGbound
  have hmiss : ∃ l < S, bitM (B x) l ≠ 1 := by
    by_contra hn
    have hall : ∀ l < S, bitM (B x) l = 1 := by
      intro l hl
      by_contra hb
      exact hn ⟨l, hl, hb⟩
    have hc := hBcard x
    rw [cardMask_eq_endpoint_of_all_bits hI0 S (B x) hall] at hc
    exact not_lt_of_ge hc hsmall
  obtain ⟨l, hl, hBl⟩ := hmiss
  obtain ⟨P, hP, hPgood⟩ := hBprune l hl
  exact ⟨l, hl, P, hP, hPgood x hBl⟩

theorem exists_pruned_forest_avoiding_label (hI0 : ModelsISigma 0 M ∅)
    (d : ℕ) (I : Fin d → M) (V : Fin d → M → M)
    (hV : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ V j (v 0)))
    (ZB Z S m : M) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGbound : ∀ a, cardMask S (G a) ≤ m)
    (hsmall : (2 : M) ^ (d + 1) * m < S) :
    ∃ l < S, ∃ Z' < exp2 ZB, cardMask ZB Z ≤ 2 * cardMask ZB Z' ∧
      ∃ P : Fin d → M → M,
        (∀ j, Delta0Function (fun v : Fin 1 → M ↦ P j (v 0))) ∧
        ∀ z < ZB, bitM Z' z = 1 → bitM Z z = 1 ∧
          PrunesAvoiding d I V P z l G := by
  let V' : Fin (d + 1) → M → M := Fin.cons (fun _ ↦ Z) V
  have hV' : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ V' j (v 0)) := by
    intro j
    cases j using Fin.cases with
    | zero => exact .const Z
    | succ j => exact hV j
  obtain ⟨l, hl, P, hP, hp⟩ := exists_pruned_tree_avoiding_label hI0 (d + 1)
    (Fin.cons ZB I) V' hV' S m 0 G hG hGbound hsmall
  exact ⟨l, hl, P 0 0, hp.1, hp.2.1, fun j ↦ P j.succ,
    fun j ↦ hP j.succ, hp.2.2⟩

end Pigeonhole_Principle.RandomBlock
