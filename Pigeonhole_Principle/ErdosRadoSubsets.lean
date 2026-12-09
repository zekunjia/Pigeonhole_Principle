module

public import Pigeonhole_Principle.ErdosRadoRefinement
public import Pigeonhole_Principle.TupleCoding
public import Mathlib.Order.WellFounded

@[expose] public section

namespace Pigeonhole_Principle.ErdosRado

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_fin_index (r : ℕ) {i : M} (hi : i < (r : M)) :
    ∃ j : Fin r, (j.val : M) = i := by
  induction r with
  | zero => rw [Nat.cast_zero] at hi; exact (not_lt_of_ge zero_le hi).elim
  | succ r ih =>
    rw [Nat.cast_add_one] at hi
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hi) with hlt | heq
    · obtain ⟨j, hj⟩ := ih hlt
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last r, heq.symm⟩

theorem exists_increasing_tuple_mask (hI0 : ModelsISigma 0 M ∅)
    (s : M) {r : ℕ} (v : Fin r → M) (hv : StrictMono v) (hvs : ∀ j, v j < s) :
    ∃ X < exp2 s, cardMask s X = (r : M) ∧
      ∀ x < s, bitM X x = 1 ↔ ∃ j : Fin r, v j = x := by
  let c := tupleCode s v
  have hcs : ∀ j : Fin r, seqAt s c (j.val : M) = v j :=
    seqAt_tupleCode hI0 s v (fun j ↦ (hvs j).trans (lt_exp2 s))
  have hp : Delta0Definable (fun w : Fin 1 → M ↦
      ∃ i < (r : M), seqAt s c i = w 0) := by
    have hb : Delta0Definable (fun w : Fin 2 → M ↦ seqAt s c (w 1) = w 0) :=
      (Delta0Function.seq hI0 (.const s) (.const c) (.var 1)).eq (.var 0)
    exact (hb.bounded_ex (.const (r : M))).congr (fun _ ↦ Iff.rfl)
  obtain ⟨X, hX, hXs⟩ := hp.exists_bitmask hI0 s
  simp only [Matrix.cons_val_zero] at hXs
  have hbound : ∀ i < (r : M), seqAt s c i < s := by
    intro i hi
    obtain ⟨j, rfl⟩ := exists_fin_index r hi
    rw [hcs j]
    exact hvs j
  have hinc : ∀ i j : M, i < j → j < (r : M) → seqAt s c i < seqAt s c j := by
    intro i j hij hj
    obtain ⟨a, rfl⟩ := exists_fin_index r (hij.trans hj)
    obtain ⟨b, rfl⟩ := exists_fin_index r hj
    rw [hcs a, hcs b]
    exact hv (natCast_strictMono.lt_iff_lt.mp hij)
  refine ⟨X, hX, cardMask_coded_image hI0 s X s c (r : M) hbound hinc hXs, ?_⟩
  intro x hx
  rw [hXs x hx]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨j, rfl⟩ := exists_fin_index r hi
    exact ⟨j, (hcs j).symm.trans he⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(j.val : M), natCast_strictMono j.isLt, hcs j⟩

theorem exists_subset_tuple_rows (hI0 : ModelsISigma 0 M ∅) (s : M) (r : ℕ) :
    ∃ T < exp2 ((s * (r : M)) * binomialM s (r : M)),
      (∀ j < binomialM s (r : M),
        (∀ i : Fin r, seqAt s (seqAt (s * (r : M)) T j) (i.val : M) < s) ∧
        StrictMono (fun i : Fin r ↦ seqAt s (seqAt (s * (r : M)) T j) (i.val : M))) ∧
      ∀ v : Fin r → M, StrictMono v → (∀ i, v i < s) →
        ∃ j < binomialM s (r : M),
          (fun i : Fin r ↦ seqAt s (seqAt (s * (r : M)) T j) (i.val : M)) = v := by
  let J := binomialFamilyFunction.eval ![s, (r : M)]
  let L := binomialM s (r : M)
  have hJc : cardMask (exp2 s) J = L := (binomialM_eq s (r : M)).symm
  obtain ⟨e, _he, hes, _heinc⟩ := exists_coded_enumeration hI0 (exp2 s) J L hJc.ge
  have hecard (j : M) (hj : j < L) : cardMask s (seqAt (exp2 s) e j) = (r : M) :=
    ((binomialFamilyFunction_spec hI0 s (r : M)).2 _ (hes j hj).1).mp (hes j hj).2.1
  have hecover : ∀ X < exp2 s, cardMask s X = (r : M) →
      ∃ j < L, seqAt (exp2 s) e j = X := by
    intro X hX hXc
    have hentry : ∀ j < cardMask (exp2 s) J,
        seqAt (exp2 s) e j < exp2 s ∧ bitM J (seqAt (exp2 s) e j) = 1 ∧
        cardMask (seqAt (exp2 s) e j) J = j := by simpa only [hJc] using hes
    obtain ⟨j, hj, hjX⟩ := coded_enumeration_covers hI0 (exp2 s) J e hentry X hX
      (((binomialFamilyFunction_spec hI0 s (r : M)).2 X hX).mpr hXc)
    exact ⟨j, by simpa only [hJc] using hj, hjX⟩
  have hp : Delta0Definable (fun w : Fin 2 → M ↦
      ∀ i < (r : M), seqAt s (w 1) i < s ∧
        bitM (seqAt (exp2 s) e (w 0)) (seqAt s (w 1) i) = 1 ∧
        cardMask (seqAt s (w 1) i) (seqAt (exp2 s) e (w 0)) = i) := by
    have hx : Delta0Function (fun w : Fin 3 → M ↦ seqAt s (w 1) (w 2)) :=
      .seq hI0 (.const s) (.var 1) (.var 2)
    have hA : Delta0Function (fun w : Fin 3 → M ↦ seqAt (exp2 s) e (w 0)) :=
      .seq hI0 (.const (exp2 s)) (.const e) (.var 0)
    exact (((hx.lt (.const s)).and
      (((Delta0Function.bit hI0 hA hx).eq (.const 1)).and
        ((Delta0Function.card hI0 hx hA).eq (.var 2)))).bounded_all
          (.const (r : M))).congr (fun _ ↦ Iff.rfl)
  obtain ⟨T, hT, hTs⟩ := hp.exists_seq_code hI0 (s * (r : M)) L (by
    intro j hj
    obtain ⟨z, hz, hzs, _hzinc⟩ := exists_coded_enumeration hI0 s (seqAt (exp2 s) e j)
      (r : M) (hecard j hj).ge
    exact ⟨z, hz, hzs⟩)
  have hrow (j : M) (hj : j < L) :
      ∀ i < (r : M), seqAt s (seqAt (s * (r : M)) T j) i < s ∧
        bitM (seqAt (exp2 s) e j) (seqAt s (seqAt (s * (r : M)) T j) i) = 1 ∧
        cardMask (seqAt s (seqAt (s * (r : M)) T j) i) (seqAt (exp2 s) e j) = i :=
    hTs j hj
  have hmono (j : M) (hj : j < L) :
      StrictMono (fun i : Fin r ↦ seqAt s (seqAt (s * (r : M)) T j) (i.val : M)) := by
    intro i l hil
    by_contra hn
    have hc := cardMask_mono_endpoint hI0 (seqAt (exp2 s) e j) (not_lt.mp hn)
    rw [(hrow j hj _ (natCast_strictMono l.isLt)).2.2,
      (hrow j hj _ (natCast_strictMono i.isLt)).2.2] at hc
    exact not_le_of_gt (natCast_strictMono hil) hc
  refine ⟨T, hT, fun j hj ↦ ⟨fun i ↦ (hrow j hj _ (natCast_strictMono i.isLt)).1,
    hmono j hj⟩, ?_⟩
  intro v hv hvs
  obtain ⟨X, hX, hXc, hXs⟩ := exists_increasing_tuple_mask hI0 s v hv hvs
  obtain ⟨j, hj, hjX⟩ := hecover X hX hXc
  refine ⟨j, hj, (hmono j hj).range_inj_of_wellFoundedLT hv |>.mp ?_⟩
  apply Set.ext
  intro x
  constructor
  · rintro ⟨i, rfl⟩
    have h := hrow j hj (i.val : M) (natCast_strictMono i.isLt)
    rw [hjX] at h
    exact (hXs _ h.1).mp h.2.1
  · rintro ⟨i, rfl⟩
    have hmem : bitM X (v i) = 1 := (hXs _ (hvs i)).mpr ⟨i, rfl⟩
    have hentry : ∀ l < cardMask s X,
        seqAt s (seqAt (s * (r : M)) T j) l < s ∧
        bitM X (seqAt s (seqAt (s * (r : M)) T j) l) = 1 ∧
        cardMask (seqAt s (seqAt (s * (r : M)) T j) l) X = l := by
      simpa only [hXc, hjX] using hrow j hj
    obtain ⟨l, hl, hli⟩ := coded_enumeration_covers hI0 s X
      (seqAt (s * (r : M)) T j) hentry (v i) (hvs i) hmem
    rw [hXc] at hl
    obtain ⟨b, rfl⟩ := exists_fin_index r hl
    exact ⟨b, hli⟩

end Pigeonhole_Principle.ErdosRado
