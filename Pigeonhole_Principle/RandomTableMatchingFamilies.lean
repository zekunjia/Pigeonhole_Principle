module

public import Pigeonhole_Principle.RandomTableMatching

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_table_matching_bad_families (hI0 : ModelsISigma 0 M ∅)
    (K : M) (n : ℕ) (F : M → M) (h : (Fin 2 → M) → M)
    (hy : ∀ m : ℕ, (m : M) < exp2 K)
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hh : Delta0Function h)
    (hbound : ∀ x g, g < exp2 (K * (exp2 K) ^ 4) →
      bitM (F x) g = 1 → h ![x, g] < exp2 K) :
    let S : M := (exp2 K) ^ 4
    let I : M := exp2 (K * S)
    ∃ C : (Fin 2 → M) → M, ∃ B : M → M,
      Delta0Function C ∧ Delta0Function (fun v : Fin 1 → M ↦ B (v 0)) ∧
      (∀ x r, C ![x, r] < exp2 I) ∧
      (∀ x r g, g < I → (bitM (C ![x, r]) g = 1 ↔
        bitM (F x) g = 1 ∧ seqAt K g r = h ![x, g])) ∧
      (∀ x, B x < exp2 S ∧ cardMask S (B x) < (exp2 K) ^ 2) ∧
      ∀ x, I ≤ S ^ n * cardMask I (F x) →
        ∀ r < S, bitM (B x) r ≠ 1 → I ≤ S ^ (n + 2) * cardMask I (C ![x, r]) := by
  let y : M := exp2 K
  let S : M := y ^ 4
  let I : M := exp2 (K * S)
  have hp : Delta0Definable (fun v : Fin 3 → M ↦
      bitM (F (v 0)) (v 2) = 1 ∧ seqAt K (v 2) (v 1) = h ![v 0, v 2]) :=
    ((Delta0Function.bit hI0 (hF.onVar 0) (.var 2)).eq (.const 1)).and
      ((Delta0Function.seq hI0 (.const K) (.var 2) (.var 1)).eq
        (hh.binary_comp (.var 0) (.var 2)))
  obtain ⟨C, hC, hCb, hCs⟩ := hp.exists_bitmask_function hI0 I
  have hbits (x r g : M) (hg : g < I) :
      bitM (C ![x, r]) g = 1 ↔ bitM (F x) g = 1 ∧ seqAt K g r = h ![x, g] :=
    hCs ![x, r] g hg
  have hmass : Delta0Definable (fun v : Fin 2 → M ↦
      I ≤ S ^ n * cardMask I (F (v 0))) :=
    (Delta0Function.const I).le
      ((Delta0Function.const (S ^ n)).mul (.card hI0 (.const I) (hF.onVar 0)))
  have hthin : Delta0Definable (fun v : Fin 2 → M ↦
      (2 * S) * cardMask I (C v) < cardMask I (F (v 0))) :=
    ((Delta0Function.const (2 * S)).mul (.card hI0 (.const I) hC)).lt
      (.card hI0 (.const I) (hF.onVar 0))
  obtain ⟨B, hB, hBb, hBs⟩ := (hmass.and hthin).exists_bitmask_function hI0 S
  have hb (x r : M) (hr : r < S) : bitM (B ![x]) r = 1 ↔
      I ≤ S ^ n * cardMask I (F x) ∧
        (2 * S) * cardMask I (C ![x, r]) < cardMask I (F x) := by
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero] using hBs ![x] r hr
  have hBcard (x : M) : cardMask S (B ![x]) < y ^ 2 := by
    by_cases hx : I ≤ S ^ n * cardMask I (F x)
    · have hhx : Delta0Function (fun v : Fin 1 → M ↦ h ![x, v 0]) :=
        hh.binary_comp (.const x) (.var 0)
      obtain ⟨C', _hC', _hCb', hCs', B', _hBb', hBc', hBs', _hmatch⟩ :=
        exists_table_matching_bad_mask hI0 K (F x) n (fun g ↦ h ![x, g]) hy hhx
          (hbound x) hx
      have hc (r : M) : cardMask I (C ![x, r]) = cardMask I (C' r) := by
        apply cardMask_congr_of_one_iff hI0
        intro g hg
        exact (hbits x r g hg).trans (hCs' r g hg).symm
      have he : cardMask S (B ![x]) = cardMask S B' := by
        apply cardMask_congr_of_one_iff hI0
        intro r hr
        rw [hb x r hr, hBs' r hr, hc r]
        exact and_iff_right hx
      exact he ▸ hBc'
    · have he : cardMask S (B ![x]) = 0 :=
        BinaryString.cardMask_eq_zero_of_no_bits hI0
          (fun r hr hBr ↦ hx ((hb x r hr).mp hBr).1)
      rw [he]
      exact pow_pos (exp2_pos K) _
  have hy1 : 1 ≤ y := by simpa only [Nat.cast_one] using (hy 1).le
  have hS2 : (2 : M) ≤ S := by
    calc
      2 ≤ y := by simpa only [Nat.cast_ofNat] using (hy 2).le
      _ = y ^ 1 := (pow_one _).symm
      _ ≤ y ^ 4 := pow_le_pow_right' hy1 (by omega)
  refine ⟨C, fun x ↦ B ![x], hC,
    hB.congr (fun v ↦ congrArg B (by ext j; fin_cases j; rfl)),
    fun x r ↦ hCb ![x, r], hbits, fun x ↦ ⟨hBb ![x], hBcard x⟩, ?_⟩
  intro x hx r hr hBr
  apply polynomial_mass_after_matching hS2 _ hx
  exact le_of_not_gt (fun hthin' ↦ hBr ((hb x r hr).mpr ⟨hx, hthin'⟩))

end Pigeonhole_Principle.RandomBlock
