module

public import Pigeonhole_Principle.OracleTuringTraces
public import Pigeonhole_Principle.CodedChoice
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

def Segment (Z : Set M) (e a b t : M) : Prop :=
  traceData t < exp2 (traceWidth t * (traceLength t + 1)) ∧
    atTime t 0 = a ∧ atTime t (traceLength t) = b ∧
      ∀ j < traceLength t, Step Z e (atTime t j) (atTime t (j + 1))

theorem Segment.run {e x b t : M} (h : Segment Z e (initial x) b t) : Run Z e x t :=
  ⟨h.1, h.2.1, h.2.2.2⟩

theorem Segment.halts {e x b t : M} (h : Segment Z e (initial x) b t) (hb : state b = 0) :
    Halts Z e x (rightTape b) t := by
  refine ⟨h.run, ?_, ?_⟩
  · rwa [h.2.2.1]
  · rw [h.2.2.1]

theorem Segment.computes {e x b t : M} (h : Segment Z e (initial x) b t)
    (hb : state b = 0) : Computes Z e x (rightTape b) := ⟨t, h.halts hb⟩

theorem exists_segment_of_path (hI0 : ModelsISigma 0 M ∅)
    {e a b : M} {F : M → M} (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (K N : M) (hbound : ∀ j ≤ N, F j < exp2 K)
    (hzero : F 0 = a) (hlast : F N = b)
    (hstep : ∀ j < N, Step Z e (F j) (F (j + 1))) :
    ∃ t : M, traceLength t = N ∧ Segment Z e a b t := by
  obtain ⟨C, hC, hvalues⟩ := hF.exists_seq_code hI0 K (N + 1)
    (fun j hj ↦ hbound j (lt_add_one_iff.mp hj))
  have hval (j : M) (hj : j ≤ N) : seqAt K C j = F j :=
    hvalues j (lt_add_one_iff.mpr hj)
  refine ⟨mPair K (mPair N C), ?_, ?_⟩
  · simp only [traceLength, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  · simp only [Segment, traceWidth, traceLength, traceData, atTime,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    refine ⟨hC, (hval 0 zero_le).trans hzero, (hval N le_rfl).trans hlast, ?_⟩
    intro j hj
    rw [hval j hj.le, hval (j + 1) (add_one_le_iff.mpr hj)]
    exact hstep j hj

theorem exists_segment_refl (hI0 : ModelsISigma 0 M ∅) (e a : M) :
    ∃ t : M, traceLength t = 0 ∧ Segment Z e a a t :=
  exists_segment_of_path hI0 (Delta0Function.const a) a 0
    (fun _ _ ↦ lt_exp2 a) rfl rfl (fun j hj ↦ (not_lt_of_ge (zero_le : (0 : M) ≤ j) hj).elim)

theorem exists_segment_single (hI0 : ModelsISigma 0 M ∅) {e a b : M}
    (hab : Step Z e a b) : ∃ t : M, traceLength t = 1 ∧ Segment Z e a b t := by
  classical
  let F : M → M := fun j ↦ if j = 0 then a else b
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    Delta0Function.ite ((Delta0Function.var 0).eq (.const 0)) (.const a) (.const b)
  apply exists_segment_of_path hI0 hF (a + b) 1
  · intro j _
    dsimp only [F]
    split_ifs
    · exact lt_of_le_of_lt le_self_add (lt_exp2 _)
    · exact lt_of_le_of_lt le_add_self (lt_exp2 _)
  · simp [F]
  · simp [F]
  · intro j hj
    have hj0 : j = 0 := le_antisymm
      (lt_add_one_iff.mp (by simpa only [zero_add] using hj)) zero_le
    simpa [F, hj0] using hab

theorem Segment.append (hI0 : ModelsISigma 0 M ∅) {e a b c t t' : M}
    (h : Segment Z e a b t) (h' : Segment Z e b c t') :
    ∃ u : M, traceLength u = traceLength t + traceLength t' ∧ Segment Z e a c u := by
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
  apply exists_segment_of_path hI0 hF (traceWidth t + traceWidth t') (N + L)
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

theorem exists_segment (hI : ModelsOracleISigma 1 M Z) (e a N : M) :
    ∃ b t : M, traceLength t = N ∧ Segment Z e a b t := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  let φ : OracleFormula 4 := stepPredicate.formula.renameVars ![0, 2, 3]
  have hφ : φ.IsSigma0 := stepPredicate.delta0.renameVars _
  have hev (v : Fin 4 → M) : OracleHolds φ v Z ↔ Step Z (v 0) (v 2) (v 3) := by
    rw [OracleHolds, L2Formula.holds_renameVars]
    change OracleHolds stepPredicate.formula (v ∘ ![0, 2, 3]) Z ↔ _
    rw [stepPredicate.holds_iff hI0 Z, eval_stepPredicate]
    rfl
  obtain ⟨K, C, hC, h0, hstep⟩ := ModelsISigma.exists_primRec_trace hI.zero hI
    φ hφ ![e] ![Z] (by intro j; fin_cases j; simp) a N (by
      intro j _ c
      refine ⟨next Z e c, ?_⟩
      change OracleHolds φ _ Z
      rw [hev]
      simp [Fin.snoc, Step])
  refine ⟨seqAt K C N, mPair K (mPair N C), ?_, ?_⟩
  · simp only [traceLength, mUnpair2_mPair hI0, mUnpair1_mPair hI0]
  · simp only [Segment, traceWidth, traceLength, traceData, atTime,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    refine ⟨hC, h0, True.intro, fun j hj ↦ ?_⟩
    have hs := (hev _).mp (hstep j hj)
    simpa [Fin.snoc] using hs

end Pigeonhole_Principle.OracleTuring
