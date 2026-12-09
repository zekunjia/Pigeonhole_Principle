module

public import Pigeonhole_Principle.OracleCounterTraces
public import Pigeonhole_Principle.CodedOraclePaths

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

variable {M : Type*} [ExpArith M] {r n : ℕ}

def ActiveStep (Z : Set M) (P : Program r n) (a b : M) : Prop :=
  EncodedStep Z P a b ∧ mUnpair1 a ≠ 0

def ActiveSegment (Z : Set M) (P : Program r n)
    (a b : Configuration r n M) (t : M) : Prop :=
  Segment Z P a b t ∧ ∀ j < traceLength t, mUnpair1 (atTime t j) ≠ 0

def ActiveReaches (Z : Set M) (P : Program r n)
    (a b : Configuration r n M) : Prop := ∃ t, ActiveSegment Z P a b t

variable {Z : Set M} {P : Program r n} {a b c : Configuration r n M}

theorem ActiveSegment.path {t : M} (h : ActiveSegment Z P a b t) :
    CodedOraclePath.IsPath (ActiveStep Z P) (traceWidth t) (traceData t) (traceLength t)
      (encode a) (encode b) :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, fun j hj ↦ ⟨h.1.2.2.2 j hj, h.2 j hj⟩⟩

theorem exists_activeSegment_of_path (hI0 : ModelsISigma 0 M ∅) {K C N : M}
    (h : CodedOraclePath.IsPath (ActiveStep Z P) K C N (encode a) (encode b)) :
    ∃ t : M, traceLength t = N ∧ ActiveSegment Z P a b t := by
  refine ⟨mPair K (mPair N C), ?_, ?_, ?_⟩
  · simp only [traceLength, OracleTuring.traceLength, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  · simp only [Segment, RawSegment, traceWidth, traceLength, traceData, atTime,
      OracleTuring.traceWidth, OracleTuring.traceLength, OracleTuring.traceData, OracleTuring.atTime,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨h.1, h.2.1, h.2.2.1, fun j hj ↦ (h.2.2.2 j hj).1⟩
  · simp only [traceLength, atTime, OracleTuring.traceWidth, OracleTuring.traceLength,
      OracleTuring.traceData, OracleTuring.atTime, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact fun j hj ↦ (h.2.2.2 j hj).2

theorem ActiveSegment.append (hI0 : ModelsISigma 0 M ∅) {t t' : M}
    (h : ActiveSegment Z P a b t) (h' : ActiveSegment Z P b c t') :
    ∃ u : M, traceLength u = traceLength t + traceLength t' ∧ ActiveSegment Z P a c u := by
  obtain ⟨E, hE⟩ := h.path.append hI0 h'.path
  exact exists_activeSegment_of_path hI0 hE

theorem ActiveReaches.reaches (h : ActiveReaches Z P a b) : Reaches Z P a b := by
  obtain ⟨t, ht, _⟩ := h
  exact ⟨t, ht⟩

theorem ActiveReaches.path (h : ActiveReaches Z P a b) :
    ∃ K C N : M, CodedOraclePath.IsPath (ActiveStep Z P) K C N (encode a) (encode b) := by
  obtain ⟨t, ht, hactive⟩ := h
  exact ⟨traceWidth t, traceData t, traceLength t, ht.1, ht.2.1, ht.2.2.1,
    fun j hj ↦ ⟨ht.2.2.2 j hj, hactive j hj⟩⟩

theorem ActiveReaches.of_path (hI0 : ModelsISigma 0 M ∅) {K C N : M}
    (h : CodedOraclePath.IsPath (ActiveStep Z P) K C N (encode a) (encode b)) :
    ActiveReaches Z P a b := by
  refine ⟨mPair K (mPair N C), ?_, ?_⟩
  · simp only [Segment, RawSegment, traceWidth, traceLength, traceData, atTime,
      OracleTuring.traceWidth, OracleTuring.traceLength, OracleTuring.traceData, OracleTuring.atTime,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨h.1, h.2.1, h.2.2.1, fun j hj ↦ (h.2.2.2 j hj).1⟩
  · simp only [traceLength, atTime, OracleTuring.traceWidth, OracleTuring.traceLength,
      OracleTuring.traceData, OracleTuring.atTime, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact fun j hj ↦ (h.2.2.2 j hj).2

theorem ActiveReaches.trans (hI0 : ModelsISigma 0 M ∅)
    (h : ActiveReaches Z P a b) (h' : ActiveReaches Z P b c) : ActiveReaches Z P a c := by
  obtain ⟨K, C, N, hp⟩ := h.path
  obtain ⟨L, D, N', hp'⟩ := h'.path
  obtain ⟨E, hE⟩ := hp.append hI0 hp'
  exact .of_path hI0 hE

theorem ActiveReaches.refl (hI0 : ModelsISigma 0 M ∅) (a : Configuration r n M) :
    ActiveReaches Z P a a := by
  obtain ⟨t, hlen, ht⟩ := exists_rawSegment_of_path (P := P) (Z := Z) hI0
    (Delta0Function.const (encode a)) (encode a) 0 (fun _ _ ↦ lt_exp2 _) rfl rfl
    (fun j hj ↦ (not_lt_of_ge (zero_le : (0 : M) ≤ j) hj).elim)
  exact ⟨t, ht, fun j hj ↦ (not_lt_of_ge (zero_le : (0 : M) ≤ j)
    (by simpa only [hlen] using hj)).elim⟩

theorem ActiveReaches.single (hI0 : ModelsISigma 0 M ∅)
    (ha : a.pc ≠ 0) (h : Step Z P a b) : ActiveReaches Z P a b := by
  classical
  let F : M → M := fun j ↦ if j = 0 then encode a else encode b
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    .ite ((Delta0Function.var 0).eq (.const 0)) (.const _) (.const _)
  obtain ⟨C, hC, hvalues⟩ := hF.exists_seq_code hI0 (encode a + encode b) 2 (by
    intro j _
    dsimp only [F]
    split_ifs
    · exact lt_of_le_of_lt le_self_add (lt_exp2 _)
    · exact lt_of_le_of_lt le_add_self (lt_exp2 _))
  apply ActiveReaches.of_path (K := encode a + encode b) (C := C) (N := 1) hI0
  refine ⟨by simpa only [one_add_one_eq_two] using hC,
    (hvalues 0 (by norm_num)).trans (by simp [F]),
    (hvalues 1 (by norm_num)).trans (by simp [F]), ?_⟩
  intro j hj
  have hj0 : j = 0 := le_antisymm
    (lt_add_one_iff.mp (by simpa only [zero_add] using hj)) zero_le
  subst j
  rw [hvalues 0 (by norm_num), hvalues (0 + 1) (by norm_num)]
  simp only [F, Matrix.cons_val_zero, ite_true, zero_add, one_ne_zero, ite_false]
  refine ⟨(encodedStep_encode hI0 Z P a b).mpr h, ?_⟩
  simp only [encode, mUnpair1_mPair hI0]
  intro hz
  exact ha (Fin.ext (Nat.cast_eq_zero.mp hz))

end Pigeonhole_Principle.OracleCounter
