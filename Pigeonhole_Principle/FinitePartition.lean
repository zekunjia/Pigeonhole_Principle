module

public import Pigeonhole_Principle.CodedImages
public import Pigeonhole_Principle.CodedChoice

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem exists_composed_coded_sequence (hI0 : ModelsISigma 0 M S)
    (K c L d a : M) :
    ∃ e < exp2 (K * a),
      ∀ x < a, seqAt K e x = seqAt K c (seqAt L d x) := by
  let φ : L2Formula 6 0 :=
    .bdExLt (.exp2 (.var 2))
      (.and (seqAtEqFormula (.var 2) (.var 3) (.var 4) (.var 6))
        (seqAtEqFormula (.var 0) (.var 1) (.var 6) (.var 5)))
  have hφ : φ.IsSigma0 := .bdExLt _
    (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))
  let v : Fin 4 → M := ![K, c, L, d]
  have hev (x z : M) : φ.Holds (Fin.snoc (Fin.snoc v x) z) Fin.elim0 ↔
      seqAt K c (seqAt L d x) = z := by
    simp only [φ, L2Formula.holds_bdExLt, L2Formula.holds_and,
      holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_var]
    change (∃ y < exp2 L, seqAt L d x = y ∧ seqAt K c y = z) ↔ _
    constructor
    · rintro ⟨y, _, hy, hz⟩
      rwa [hy]
    · intro h
      exact ⟨seqAt L d x, seqAt_lt hI0 _ _ _, rfl, h⟩
  obtain ⟨e, he, hs⟩ := exists_seq_code_of_isigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ j.elim0) K a
    (fun x _ ↦ ⟨seqAt K c (seqAt L d x), seqAt_lt hI0 _ _ _,
      (hev x _).mpr rfl⟩)
  exact ⟨e, he, fun x hx ↦ ((hev x _).mp (hs x hx)).symm⟩

theorem coded_partition_sequence (hI0 : ModelsISigma 0 M S)
    (B A K c k a : M) (hsize : k * a + 1 ≤ cardMask B A)
    (hcolor : ∀ x < B, bitM A x = 1 → seqAt K c x < k) :
    ∃ i < k, ∃ e < exp2 (B * (a + 1)),
      (∀ j < a + 1, seqAt B e j < B ∧ bitM A (seqAt B e j) = 1 ∧
        seqAt K c (seqAt B e j) = i) ∧
      (∀ j l : M, j < l → l < a + 1 → seqAt B e j < seqAt B e l) := by
  let N := k * a + 1
  obtain ⟨d, _, hd, hdinc⟩ := exists_coded_enumeration hI0 B A N hsize
  obtain ⟨f, _, hf⟩ := exists_composed_coded_sequence hI0 K c B d N
  have hfc : ∀ x < k * a + 1, seqAt K f x < k := by
    intro x hx
    rw [hf x hx]
    exact hcolor _ (hd x hx).1 (hd x hx).2.1
  obtain ⟨i, hi, q, _, hq, hqinc⟩ := coded_ramsey_singletons hI0 K f k a hfc
  obtain ⟨e, he, hev⟩ := exists_composed_coded_sequence hI0 B d N q (a + 1)
  refine ⟨i, hi, e, he, ?_, ?_⟩
  · intro j hj
    obtain ⟨hqbound, hqcolor⟩ := hq j hj
    obtain ⟨hbound, hmem, _⟩ := hd (seqAt N q j) hqbound
    rw [hev j hj]
    refine ⟨hbound, hmem, ?_⟩
    rw [← hf (seqAt N q j) hqbound]
    exact hqcolor
  · intro j l hjl hla
    rw [hev j (lt_trans hjl hla), hev l hla]
    exact hdinc _ _ (hqinc j l hjl hla) (hq l hla).1

theorem exists_monochromatic_subset (hI0 : ModelsISigma 0 M S)
    (B A K c k a : M) (hsize : k * a + 1 ≤ cardMask B A)
    (hcolor : ∀ x < B, bitM A x = 1 → seqAt K c x < k) :
    ∃ i < k, ∃ H < exp2 B, cardMask B H = a + 1 ∧
      ∀ x < B, bitM H x = 1 →
        bitM A x = 1 ∧ seqAt K c x = i := by
  obtain ⟨i, hi, e, _, he, heinc⟩ := coded_partition_sequence hI0 B A K c k a hsize hcolor
  let φ : L2Formula 4 0 :=
    .bdExLt (.add (.var 2) .one)
      (seqAtEqFormula (.var 0) (.var 1) (.var 4) (.var 3))
  have hφ : φ.IsSigma0 := .bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _)
  let v : Fin 3 → M := ![B, e, a]
  have hev (x : M) : φ.Holds (Fin.snoc v x) Fin.elim0 ↔
      ∃ j < a + 1, seqAt B e j = x := by
    simp only [φ, L2Formula.holds_bdExLt, holds_seqAtEqFormula_iff hI0,
      L2Term.eval_var, L2Term.eval_add, L2Term.eval_one]
    rfl
  obtain ⟨H, hH, hbits⟩ := exists_bitmask_of_sigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ j.elim0) B
  have himage : ∀ x < B, bitM H x = 1 ↔ ∃ j < a + 1, seqAt B e j = x :=
    fun x hx ↦ (hbits x hx).trans (hev x)
  refine ⟨i, hi, H, hH, cardMask_coded_image hI0 B H B e (a + 1)
    (fun j hj ↦ (he j hj).1) heinc himage, ?_⟩
  intro x hx hbit
  obtain ⟨j, hj, hje⟩ := (himage x hx).mp hbit
  have h := (he j hj).2
  rwa [hje] at h

theorem exists_monochromatic_subset_of_mul_le (hI0 : ModelsISigma 0 M S)
    (B A K c k a : M) (hk : 0 < k) (hsize : k * a ≤ cardMask B A)
    (hcolor : ∀ x < B, bitM A x = 1 → seqAt K c x < k) :
    ∃ i < k, ∃ H < exp2 B, cardMask B H = a ∧
      ∀ x < B, bitM H x = 1 →
        bitM A x = 1 ∧ seqAt K c x = i := by
  by_cases ha : a = 0
  · subst a
    refine ⟨0, hk, 0, exp2_pos B, cardMask_zero hI0 B, ?_⟩
    intro x _ hx
    rw [bitM_zero] at hx
    exact (zero_ne_one hx).elim
  · have ha0 : 0 < a := lt_of_le_of_ne zero_le (Ne.symm ha)
    obtain ⟨d, hd⟩ := exists_add_of_le
      (show (1 : M) ≤ a by simpa only [zero_add] using add_one_le_iff.mpr ha0)
    have hda : a = d + 1 := by simpa only [add_comm] using hd
    have hk1 : (1 : M) ≤ k := by
      simpa only [zero_add] using add_one_le_iff.mpr hk
    have hs : k * d + 1 ≤ cardMask B A := calc
      k * d + 1 ≤ k * d + k := add_le_add_right hk1 _
      _ = k * a := by rw [hda]; ring
      _ ≤ cardMask B A := hsize
    simpa only [hda] using exists_monochromatic_subset hI0 B A K c k d hs hcolor

end Pigeonhole_Principle
