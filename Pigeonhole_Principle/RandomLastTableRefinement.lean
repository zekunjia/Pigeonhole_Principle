module

public import Pigeonhole_Principle.RandomPositiveTreeLayers
public import Pigeonhole_Principle.RandomRadixSubfibers
public import Pigeonhole_Principle.RandomTableMatchingFamilies

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_positive_last_table_matching (hI0 : ModelsISigma 0 M ∅)
    {d : ℕ} {I N S : Fin d → M} {E : Fin d → M → M}
    {root B : M} {X : Set M} (hB : 0 < B) (hS : ∀ j, 2 ≤ S j)
    (h : PositiveTree d I N S E root X) (hX : ∀ x ∈ X, x < B)
    (K : M) (n : ℕ) (F : M → M) (f : (Fin 2 → M) → M)
    (hy : ∀ m : ℕ, (m : M) < exp2 K)
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hf : Delta0Function f)
    (hfb : ∀ x g, g < exp2 (K * (exp2 K) ^ 4) →
      bitM (F x) g = 1 → f ![x, g] < exp2 K)
    (hmass : ∀ x ∈ X, exp2 (K * (exp2 K) ^ 4) ≤
      ((exp2 K) ^ 4) ^ n * cardMask (exp2 (K * (exp2 K) ^ 4)) (F x)) :
    let A := exp2 (K * (exp2 K) ^ 4)
    ∃ r < (exp2 K) ^ 4,
      PositiveTree (d + 1) (Fin.snoc I (B * A)) (Fin.snoc N A)
        (Fin.snoc S ((exp2 K) ^ 4))
        (Fin.snoc E (radixFibers hI0 B A hB).mask) root
        {z | z < B * A ∧ modM z B ∈ X ∧ bitM (F (modM z B)) (divM z B) = 1 ∧
          seqAt K (divM z B) r = f ![modM z B, divM z B]} := by
  let y := exp2 K
  let T := y ^ 4
  let A := exp2 (K * T)
  obtain ⟨C, G, hC, hG, _hCb, hCbits, hGb, hmatch⟩ :=
    exists_table_matching_bad_families hI0 K n F f hy hF hf hfb
  have hsmall : (2 : M) ^ d * y ^ 2 < T := by
    apply lt_of_le_of_lt _ (pruning_labels_lt_table_positions hy d)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right' (by norm_num : (1 : M) ≤ 2) (Nat.le_succ d)) zero_le
  obtain ⟨r, hr, hp⟩ := h.exists_avoiding_label hI0 hS T (y ^ 2) G hG
    (fun x ↦ (hGb x).2.le) hsmall
  obtain ⟨W, hW, hWb, hWc, hWbits⟩ := exists_radix_subfiber_masks hI0 B A hB
    (fun x ↦ C ![x, r]) (hC.binary_comp (.var 0) (.const r))
  refine ⟨r, hr, hp.snoc hW (m := n + 2) ?_⟩
  intro x hx
  refine ⟨hWb x, ?_, fun z hz hWz ↦ ?_⟩
  · rw [hWc x]
    exact hmatch x (hmass x hx.1) r hr hx.2
  · obtain ⟨he, hCz⟩ := (hWbits x z hz).mp hWz
    have he' : modM z B = x := he.trans (modM_of_lt (hX x hx.1))
    have hg : divM z B < A := BinaryString.divM_lt_of_lt_mul hI0 hB hz
    obtain ⟨hFz, hval⟩ := (hCbits x r (divM z B) hg).mp hCz
    refine ⟨((radixFibers hI0 B A hB).bits x z hz).mpr he, hz, ?_, ?_, ?_⟩
    · simpa only [he'] using hx.1
    · simpa only [he'] using hFz
    · simpa only [he'] using hval

end Pigeonhole_Principle.RandomBlock
