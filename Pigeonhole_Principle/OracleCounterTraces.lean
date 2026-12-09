module

public import Pigeonhole_Principle.OracleCounterSyntax

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

noncomputable abbrev traceWidth {M : Type*} [ExpArith M] := OracleTuring.traceWidth (M := M)
noncomputable abbrev traceLength {M : Type*} [ExpArith M] := OracleTuring.traceLength (M := M)
noncomputable abbrev traceData {M : Type*} [ExpArith M] := OracleTuring.traceData (M := M)
noncomputable abbrev atTime {M : Type*} [ExpArith M] := OracleTuring.atTime (M := M)

variable {M : Type u} [ExpArith M] {r n : ℕ}

def RawSegment (Z : Set M) (P : Program r n) (a b t : M) : Prop :=
  traceData t < exp2 (traceWidth t * (traceLength t + 1)) ∧
    atTime t 0 = a ∧ atTime t (traceLength t) = b ∧
      ∀ j < traceLength t, EncodedStep Z P (atTime t j) (atTime t (j + 1))

def Segment (Z : Set M) (P : Program r n) (a b : Configuration r n M) (t : M) : Prop :=
  RawSegment Z P (encode a) (encode b) t

def Reaches (Z : Set M) (P : Program r n) (a b : Configuration r n M) : Prop :=
  ∃ t, Segment Z P a b t

namespace Syntax

noncomputable def rawSegmentPredicate (P : Program r n) : OP 3 :=
  let T : UF 3 := .var 2
  let K := T.unpairLeft
  let N := T.unpairRight.unpairLeft
  let C := T.unpairRight.unpairRight
  (OracleProgram.lt C (K.mul (N.add (.const 1))).exp2).and
    ((eq (.seq K C (.const 0)) (.var 0)).and
      ((eq (.seq K C N) (.var 1)).and
        (((stepPredicate P).comp
          ![.seq (K.comp (fun i ↦ .var i.castSucc)) (C.comp (fun i ↦ .var i.castSucc)) (.var 3),
            .seq (K.comp (fun i ↦ .var i.castSucc)) (C.comp (fun i ↦ .var i.castSucc)) ((UniformBoundedFunction.var 3).add (.const 1))]).allBound N)))

theorem eval_rawSegmentPredicate (hI0 : ModelsISigma 0 M ∅) (P : Program r n)
    (Z : Set M) (v : Fin 3 → M) :
    (rawSegmentPredicate P).eval Z v ↔ RawSegment Z P (v 0) (v 1) (v 2) := by
  simp only [rawSegmentPredicate, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_comp, UniformOraclePredicate.eval_allBound,
    OracleProgram.lt, UniformOraclePredicate.eval_arithmetic, UniformBoundedPredicate.eval_lt,
    eval_eq, UniformBoundedFunction.eval_seq, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_unpairRight, UniformBoundedFunction.eval_mul,
    UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_comp, Nat.cast_one, Nat.cast_zero,
    eval_stepPredicate hI0, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

end Syntax

theorem rawSegment_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (P : Program r n) :
    OracleDelta0Definable Z (fun v : Fin 3 → M ↦ RawSegment Z P (v 0) (v 1) (v 2)) :=
  ((Syntax.rawSegmentPredicate P).definable hI0 Z).congr
    (Syntax.eval_rawSegmentPredicate hI0 P Z)

variable {Z : Set M} {P : Program r n}

theorem Segment.configuration_at {a b : Configuration r n M} {t j : M}
    (h : Segment Z P a b t) (hj : j ≤ traceLength t) :
    ∃ c : Configuration r n M, encode c = atTime t j := by
  rcases lt_or_eq_of_le hj with hj' | rfl
  · obtain ⟨c, hc, _⟩ := h.2.2.2 j hj'
    exact ⟨c, hc⟩
  · exact ⟨b, h.2.2.1.symm⟩

theorem exists_rawSegment_of_path (hI0 : ModelsISigma 0 M ∅)
    {a b : M} {F : M → M} (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (K N : M) (hbound : ∀ j ≤ N, F j < exp2 K)
    (hzero : F 0 = a) (hlast : F N = b)
    (hstep : ∀ j < N, EncodedStep Z P (F j) (F (j + 1))) :
    ∃ t : M, traceLength t = N ∧ RawSegment Z P a b t := by
  obtain ⟨C, hC, hvalues⟩ := hF.exists_seq_code hI0 K (N + 1)
    (fun j hj ↦ hbound j (lt_add_one_iff.mp hj))
  have hval (j : M) (hj : j ≤ N) : seqAt K C j = F j :=
    hvalues j (lt_add_one_iff.mpr hj)
  refine ⟨mPair K (mPair N C), ?_, ?_⟩
  · simp only [traceLength, OracleTuring.traceLength, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  · simp only [RawSegment, traceWidth, traceLength, traceData, atTime,
      OracleTuring.traceWidth, OracleTuring.traceLength, OracleTuring.traceData, OracleTuring.atTime,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    refine ⟨hC, (hval 0 zero_le).trans hzero, (hval N le_rfl).trans hlast, ?_⟩
    intro j hj
    rw [hval j hj.le, hval (j + 1) (add_one_le_iff.mpr hj)]
    exact hstep j hj

theorem exists_segment_of_path (hI0 : ModelsISigma 0 M ∅)
    {a b : Configuration r n M} {F : M → Configuration r n M}
    (hF : Delta0Function (fun v : Fin 1 → M ↦ encode (F (v 0))))
    (K N : M) (hbound : ∀ j ≤ N, encode (F j) < exp2 K)
    (hzero : F 0 = a) (hlast : F N = b)
    (hstep : ∀ j < N, Step Z P (F j) (F (j + 1))) :
    ∃ t : M, traceLength t = N ∧ Segment Z P a b t := by
  apply exists_rawSegment_of_path hI0 hF K N hbound
    (congrArg encode hzero) (congrArg encode hlast)
  exact fun j hj ↦ (encodedStep_encode hI0 Z P _ _).mpr (hstep j hj)

theorem Reaches.refl (hI0 : ModelsISigma 0 M ∅) (a : Configuration r n M) :
    Reaches Z P a a := by
  obtain ⟨t, _, ht⟩ := exists_rawSegment_of_path (P := P) (Z := Z) hI0
    (Delta0Function.const (encode a)) (encode a) 0 (fun _ _ ↦ lt_exp2 _) rfl rfl
    (fun j hj ↦ (not_lt_of_ge (zero_le : (0 : M) ≤ j) hj).elim)
  exact ⟨t, ht⟩

theorem Reaches.single (hI0 : ModelsISigma 0 M ∅) {a b : Configuration r n M}
    (h : Step Z P a b) : Reaches Z P a b := by
  classical
  let F : M → M := fun j ↦ if j = 0 then encode a else encode b
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    Delta0Function.ite ((Delta0Function.var 0).eq (.const 0)) (.const _) (.const _)
  obtain ⟨t, _, ht⟩ := exists_rawSegment_of_path (P := P) (Z := Z) (a := encode a) (b := encode b) hI0 hF
    (encode a + encode b) 1 (by
      intro j _
      dsimp only [F]
      split_ifs
      · exact lt_of_le_of_lt le_self_add (lt_exp2 _)
      · exact lt_of_le_of_lt le_add_self (lt_exp2 _))
    (by simp [F]) (by simp [F]) (by
      intro j hj
      have hj0 : j = 0 := le_antisymm
        (lt_add_one_iff.mp (by simpa only [zero_add] using hj)) zero_le
      simpa [F, hj0] using (encodedStep_encode hI0 Z P a b).mpr h)
  exact ⟨t, ht⟩

theorem RawSegment.append (hI0 : ModelsISigma 0 M ∅) {a b c t t' : M}
    (h : RawSegment Z P a b t) (h' : RawSegment Z P b c t') :
    ∃ u : M, traceLength u = traceLength t + traceLength t' ∧ RawSegment Z P a c u := by
  classical
  let N := traceLength t
  let L := traceLength t'
  let F : M → M := fun j ↦ if j < N then atTime t j else atTime t' (subM j N)
  have hsub : Delta0Function (fun v : Fin 1 → M ↦ subM (v 0) N) :=
    ((UniformBoundedFunction.subM (.var 0) (.var 1)).delta0 hI0).comp
      ![fun v : Fin 1 → M ↦ v 0, fun _ ↦ N]
      (by intro i; fin_cases i
          · exact .var 0
          · exact .const N)
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    Delta0Function.ite ((Delta0Function.var 0).lt (.const N))
      (.seq hI0 (.const (traceWidth t)) (.const (traceData t)) (.var 0))
      (.seq hI0 (.const (traceWidth t')) (.const (traceData t')) hsub)
  have hleft (j : M) (hj : j ≤ N) : F j = atTime t j := by
    by_cases hj' : j < N
    · simp [F, hj']
    · have heq : j = N := le_antisymm hj (le_of_not_gt hj')
      rw [heq]
      simp only [F, lt_self_iff_false, ite_false, subM_self]
      exact h'.2.1.trans h.2.2.1.symm
  have hright (j : M) (hj : N ≤ j) : F j = atTime t' (subM j N) := by
    simp only [F, not_lt_of_ge hj, ite_false]
  apply exists_rawSegment_of_path hI0 hF (traceWidth t + traceWidth t') (N + L)
  · intro j _
    dsimp only [F]
    split_ifs
    · exact lt_of_lt_of_le (seqAt_lt hI0 _ _ _) (exp2_mono le_self_add)
    · exact lt_of_lt_of_le (seqAt_lt hI0 _ _ _) (exp2_mono le_add_self)
  · exact (hleft 0 zero_le).trans h.2.1
  · rw [hright (N + L) le_self_add, add_subM_cancel_left]
    exact h'.2.2.1
  · intro j hj
    by_cases hjN : j < N
    · rw [hleft j hjN.le, hleft (j + 1) (add_one_le_iff.mpr hjN)]
      exact h.2.2.2 j hjN
    · have hNj : N ≤ j := le_of_not_gt hjN
      have hsucc : subM (j + 1) N = subM j N + 1 := by
        apply (subM_eq_iff (hNj.trans (le_add_of_nonneg_right zero_le))).mpr
        rw [← add_assoc, add_subM_cancel hNj]
      have hlt : subM j N < L := by
        apply (add_lt_add_iff_left N).mp
        rwa [add_subM_cancel hNj]
      rw [hright j hNj, hright (j + 1) (hNj.trans (le_add_of_nonneg_right zero_le)), hsucc]
      exact h'.2.2.2 _ hlt

theorem Reaches.trans (hI0 : ModelsISigma 0 M ∅) {a b c : Configuration r n M}
    (h : Reaches Z P a b) (h' : Reaches Z P b c) : Reaches Z P a c := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  obtain ⟨u, _, hu⟩ := ht.append hI0 ht'
  exact ⟨u, hu⟩

end Pigeonhole_Principle.OracleCounter
