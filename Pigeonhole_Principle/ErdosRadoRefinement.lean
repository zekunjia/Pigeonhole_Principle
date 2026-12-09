module

public import Pigeonhole_Principle.BinomialCoding
public import Pigeonhole_Principle.InternalPowerLaws
public import Pigeonhole_Principle.FinitePartition
public import Pigeonhole_Principle.PairSetExtension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem binomialM_le_succ (hI0 : ModelsISigma 0 M ∅) (n k : M) :
    binomialM n k ≤ binomialM (n + 1) k := by
  by_cases hk : k = 0
  · rw [hk, binomialM_zero_right hI0, binomialM_zero_right hI0]
  · have hp : 0 < k := lt_of_le_of_ne zero_le (Ne.symm hk)
    obtain ⟨d, hd⟩ := exists_add_of_le
      (show (1 : M) ≤ k by simpa only [zero_add] using add_one_le_iff.mpr hp)
    have hkd : k = d + 1 := by simpa only [add_comm] using hd
    rw [hkd, binomialM_succ_succ hI0]
    exact le_add_of_nonneg_right zero_le

theorem binomialM_mono_left (hI0 : ModelsISigma 0 M ∅) {m n : M}
    (hmn : m ≤ n) (k : M) : binomialM m k ≤ binomialM n k := by
  obtain ⟨d, hd⟩ := exists_add_of_le hmn
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      binomialM m k ≤ binomialM (m + v 0) k) :=
    (Delta0Function.const (binomialM m k)).le
      (Delta0Function.binomialM hI0 ((Delta0Function.const m).add (.var 0)) (.const k))
  have hall : ∀ t, binomialM m k ≤ binomialM (m + t) k := by
    apply hp.induction hI0
    · change binomialM m k ≤ binomialM (m + 0) k
      rw [add_zero]
    · intro t ih
      change binomialM m k ≤ binomialM (m + t) k at ih
      change binomialM m k ≤ binomialM (m + (t + 1)) k
      exact ih.trans (by simpa only [add_assoc] using binomialM_le_succ hI0 (m + t) k)
  rw [hd]
  exact hall d

namespace ErdosRado

def RowsStable (B : M) (f : (Fin 2 → M) → M) (s H : M) : Prop :=
  ∀ j < s, ∀ x < B, ∀ y < B, bitM H x = 1 → bitM H y = 1 →
    f ![j, x] = f ![j, y]

theorem delta0_rowsStable (hI0 : ModelsISigma 0 M ∅) (B : M)
    {f : (Fin 2 → M) → M} (hf : Delta0Function f) :
    Delta0Definable (fun w : Fin 2 → M ↦ RowsStable B f (w 0) (w 1)) := by
  have hfx : Delta0Function (fun w : Fin 5 → M ↦ f ![w 2, w 3]) :=
    (hf.comp ![(fun w : Fin 5 → M ↦ w 2), (fun w ↦ w 3)]
      (by intro j; fin_cases j; exact .var 2; exact .var 3)).congr
        (fun _ ↦ congrArg f (by ext j; fin_cases j <;> rfl))
  have hfy : Delta0Function (fun w : Fin 5 → M ↦ f ![w 2, w 4]) :=
    (hf.comp ![(fun w : Fin 5 → M ↦ w 2), (fun w ↦ w 4)]
      (by intro j; fin_cases j; exact .var 2; exact .var 4)).congr
        (fun _ ↦ congrArg f (by ext j; fin_cases j <;> rfl))
  have hx : Delta0Definable (fun w : Fin 5 → M ↦ bitM (w 1) (w 3) = 1) :=
    (Delta0Function.bit hI0 (.var 1) (.var 3)).eq (.const 1)
  have hy : Delta0Definable (fun w : Fin 5 → M ↦ bitM (w 1) (w 4) = 1) :=
    (Delta0Function.bit hI0 (.var 1) (.var 4)).eq (.const 1)
  exact ((((hx.imp (hy.imp (hfx.eq hfy))).bounded_all (.const B)).bounded_all
    (.const B)).bounded_all (.var 0)).congr (fun _ ↦ Iff.rfl)

def RefinementExists (B A : M) (f : (Fin 2 → M) → M) (a k L s : M) : Prop :=
  ∀ t ≤ L, s + t = L → ∃ H < exp2 B,
    powerM k t * a ≤ cardMask B H ∧ MaskSubset B H A ∧ RowsStable B f s H

theorem delta0_refinementExists (hI0 : ModelsISigma 0 M ∅) (B A a k L : M)
    {f : (Fin 2 → M) → M} (hf : Delta0Function f) :
    Delta0Definable (fun w : Fin 1 → M ↦ RefinementExists B A f a k L (w 0)) := by
  have hsize : Delta0Definable (fun w : Fin 3 → M ↦
      powerM k (w 1) * a ≤ cardMask B (w 2)) :=
    (((Delta0Function.const k).powerM hI0 (.var 1)).mul (.const a)).le
      (.card hI0 (.const B) (.var 2))
  have hsub : Delta0Definable (fun w : Fin 3 → M ↦ MaskSubset B (w 2) A) :=
    (delta0_maskSubset hI0 B).comp
      ![(fun w : Fin 3 → M ↦ w 2), (fun _ ↦ A)]
      (by intro j; fin_cases j; exact .var 2; exact .const A)
  have hstable : Delta0Definable (fun w : Fin 3 → M ↦ RowsStable B f (w 0) (w 2)) :=
    (delta0_rowsStable hI0 B hf).reindex ![0, 2]
  have hex := (hsize.and (hsub.and hstable)).bounded_ex (.const (exp2 B))
  have heq : Delta0Definable (fun w : Fin 2 → M ↦ w 0 + w 1 = L) :=
    ((Delta0Function.var 0).add (.var 1)).eq (.const L)
  exact ((heq.imp hex).bounded_all (.const (L + 1))).congr (fun w ↦ by
    change (∀ t < L + 1, w 0 + t = L → ∃ H < exp2 B,
      powerM k t * a ≤ cardMask B H ∧ MaskSubset B H A ∧ RowsStable B f (w 0) H) ↔ _
    simp only [RefinementExists, lt_add_one_iff])

theorem exists_exact_profile_refinement (hI0 : ModelsISigma 0 M ∅)
    (B A a k L : M) {f : (Fin 2 → M) → M} (hf : Delta0Function f)
    (hk : 0 < k) (hcolor : ∀ w, f w < k) (hA : A < exp2 B)
    (hsize : powerM k L * a ≤ cardMask B A) :
    ∃ H < exp2 B, cardMask B H = a ∧ MaskSubset B H A ∧ RowsStable B f L H := by
  have hbase : RefinementExists B A f a k L 0 := by
    intro t _ht hsum
    have ht : t = L := by simpa only [zero_add] using hsum
    refine ⟨A, hA, by simpa only [ht] using hsize, MaskSubset.refl B A, ?_⟩
    intro j hj
    exact (not_lt_of_ge zero_le hj).elim
  have hstep : ∀ s, RefinementExists B A f a k L s →
      RefinementExists B A f a k L (s + 1) := by
    intro s ih t _ht hsum
    have hsum' : s + (t + 1) = L := by
      simpa only [add_assoc, add_comm, add_left_comm] using hsum
    have htL : t + 1 ≤ L := by rw [← hsum']; exact le_add_of_nonneg_left zero_le
    obtain ⟨D, _hD, hDc, hDA, hstable⟩ := ih (t + 1) htL hsum'
    have hrow : Delta0Function (fun w : Fin 1 → M ↦ f ![s, w 0]) :=
      (hf.comp ![(fun _ : Fin 1 → M ↦ s), (fun w ↦ w 0)]
        (by intro j; fin_cases j; exact .const s; exact .var 0)).congr
          (fun _ ↦ congrArg f (by ext j; fin_cases j <;> rfl))
    obtain ⟨c, _hc, hcs⟩ := hrow.exists_seq_code hI0 k B
      (fun x _hx ↦ (hcolor ![s, x]).trans (lt_exp2 k))
    simp only [Matrix.cons_val_zero] at hcs
    have hDc' : k * (powerM k t * a) ≤ cardMask B D := by
      simpa only [powerM_succ hI0, mul_assoc] using hDc
    obtain ⟨i, _hi, H, hH, hHc, hHs⟩ := exists_monochromatic_subset_of_mul_le
      hI0 B D k c k (powerM k t * a) hk hDc'
      (fun x hx _hbit ↦ by rw [hcs x hx]; exact hcolor _)
    have hHD : MaskSubset B H D := fun x hx hb ↦ (hHs x hx hb).1
    refine ⟨H, hH, hHc.ge, hHD.trans hDA, ?_⟩
    intro j hj x hx y hy hHx hHy
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hj) with hjs | hjs
    · exact hstable j hjs x hx y hy (hHD x hx hHx) (hHD y hy hHy)
    · rw [hjs, ← hcs x hx, ← hcs y hy]
      exact (hHs x hx hHx).2.trans (hHs y hy hHy).2.symm
  have hall := (delta0_refinementExists hI0 B A a k L hf).induction hI0 hbase hstep
  obtain ⟨D, _hD, hDc, hDA, hstable⟩ := hall L 0 zero_le (add_zero L)
  have haD : a ≤ cardMask B D := by simpa only [powerM_zero hI0, one_mul] using hDc
  obtain ⟨H, hH, hHc, hHD⟩ := BalancedSubset.exists_submask_card hI0 B D a haD
  exact ⟨H, hH, hHc, (show MaskSubset B H D from hHD).trans hDA,
    fun j hj x hx y hy hHx hHy ↦ hstable j hj x hx y hy (hHD x hx hHx) (hHD y hy hHy)⟩

end ErdosRado

end Pigeonhole_Principle
