module

public import Pigeonhole_Principle.HalfTreeSyntax
public import Pigeonhole_Principle.OracleTreeLevelRuns
public import Pigeonhole_Principle.BinaryCutBits

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.ADR

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness
universe u
variable {M : Type u} [ExpArith M]

private def joinFormula : L2Formula 1 2 :=
  let twice : L2Term 2 := .add (.var 1) (.var 1)
  .bdExLe (.var 0) (((L2Formula.eq (.var 0) twice).and (.mem 0 (.var 1))).or
    ((L2Formula.eq (.var 0) (.add twice .one)).and (.mem 1 (.var 1))))

private theorem joinBounded : joinFormula.IsSigma0 := by
  apply L2Formula.IsSigma0.bdExLe
  exact ((L2Formula.IsSigma0.eq ..).and (.mem ..)).or ((L2Formula.IsSigma0.eq ..).and (.mem ..))

private theorem join_mem {S : Set (Set M)} (rca : ModelsRCA0 M S) {Z Y : Set M}
    (hZ : Z ∈ S) (hY : Y ∈ S) : OracleSetJoin Z Y ∈ S := by
  have zero : ModelsISigma 0 M ∅ := modelsISigma_restrict_sets rca.1.1 (Set.empty_subset _)
  have hx := rca.1.2 joinFormula joinFormula (.of_isSigma0 joinBounded) (.of_isSigma0 joinBounded)
    Fin.elim0 ![Z,Y] (by intro i; fin_cases i <;> assumption) (fun _ => Iff.rfl)
  convert hx using 1
  ext x
  rw [oracleSetJoin_mem_iff zero]
  simp only [Set.mem_ofPred_eq,joinFormula,L2Formula.holds_bdExLe,L2Formula.holds_or,L2Formula.holds_and,
    L2Formula.holds_eq,L2Formula.holds_mem,L2Term.eval_var,L2Term.eval_add,L2Term.eval_one,
    lt_add_one_iff,two_mul]
  rfl

private theorem rejection_sigma (h0 : ModelsISigma 0 M ∅) {e : M} {Z : Set M}
    (total : OracleProgram.Total e Z) (i : M) :
    OracleSigmaDefinable 1 Z (fun v : Fin 2 → M => ¬ ProgramTree e Z i (v 0) (v 1)) := by
  have h : OracleSigmaDefinable 1 Z (fun v : Fin 3 → M => OracleProgram.Computes Z e
      (mPair i (mPair (v 0) (v 1))) (v 2)) :=
    ((OracleProgram.computes_sigma1 h0 Z).comp
      ![fun _ : Fin 3 → M => e,fun v => mPair i (mPair (v 0) (v 1)),fun v => v 2]
      (by intro j; fin_cases j
          · exact .const _
          · exact .pair h0 (.const i) (.pair h0 (.var 0) (.var 1))
          · exact .var 2)).congr (fun _ => Iff.rfl)
  have ne : OracleDelta0Definable Z (fun v : Fin 3 → M => v 2 ≠ 1) :=
    (OracleDelta0Definable.of_delta0 ((Delta0Function.var 2).eq (.const 1))).not
  apply (OracleSigmaDefinable.ex (h.and_delta0 ne)).congr
  intro v
  change (∃ y, OracleProgram.Computes Z e (mPair i (mPair (v 0) (v 1))) y ∧ y ≠ 1) ↔ _
  constructor
  · rintro ⟨y,com,neq⟩ one
    exact neq (com.deterministic h0 one)
  · intro no
    obtain ⟨y,hy⟩ := total (mPair i (mPair (v 0) (v 1)))
    exact ⟨y,hy,fun eqv => no (show OracleProgram.Computes Z e (mPair i (mPair (v 0) (v 1))) 1 from eqv ▸ hy)⟩

theorem bounded_union_paths {S : Set (Set M)} (rca : ModelsRCA0 M S) {e : M} {Z Y : Set M}
    (hZ : Z ∈ S) (hY : Y ∈ S) (test : TreeTest e Z) (i d : M) :
    IsPath (TreeUnion e Z i d) Y ↔ ∃ j < d+1, IsPath (ProgramTree e Z i j) Y := by
  classical
  constructor
  · intro path
    by_contra! none
    let J := OracleSetJoin Z Y
    have hi : ModelsOracleISigma 1 M J := oracleISigma_of_rca0 rca (join_mem rca hZ hY)
    have h0 : ModelsISigma 0 M ∅ := modelsISigma_restrict_sets rca.1.1 (Set.empty_subset _)
    have bad := OracleSigmaDefinable.changeOracle (rejection_sigma h0 test.1 i) hi
      (OracleDeltaOneSet.left_join Z Y)
    have pre : OracleSigmaDefinable 1 Y (fun v : Fin 1 → M => PrefixSet (v 0) Y) :=
      (OracleArithDefinable.of_delta0 (SentenceMatrix.prefixSetPredicate.definable h0 Y)).congr
        (SentenceMatrix.eval_prefixSetPredicate Y)
    have hy := OracleSigmaDefinable.changeOracle pre hi (OracleDeltaOneSet.right_join Z Y)
    have allBad (j : M) (hj : j < d+1) : ∃ s : M, PrefixSet s Y ∧ ¬ProgramTree e Z i j s := by
      by_contra! n
      exact none j hj ⟨path.1,n⟩
    have relation : OracleSigmaDefinable 1 J
        (fun v : Fin 2 → M => PrefixSet (v 1) Y ∧ ¬ProgramTree e Z i (v 0) (v 1)) :=
      ((hy.reindex ![1]).and bad).congr (fun _ => Iff.rfl)
    obtain ⟨W,bound⟩ := relation.uniformBound hi (d+1) allBad
    obtain ⟨s,hs,ps⟩ := path.1 W
    obtain ⟨j,hj,hjs⟩ := path.2 s ps
    obtain ⟨r,hr,pr,nr⟩ := bound j hj
    have small : length r < length s := hs ▸ lt_of_le_of_lt (mUnpair1_le h0 r) hr
    have comp := pr.comparable h0 ps
    exact nr ((test.2.1 i j s hjs).2 r (comp.resolve_right (fun hp => small.not_ge hp.2.2.1)))
  · rintro ⟨j,hj,am,path⟩
    exact ⟨am,fun s h => ⟨j,hj,path s h⟩⟩

structure Presentation (Z : Set M) where
  enabled : M → M → M → Prop
  label : M → M → M → M
  flagProgram : ∃ p : M, ∀ i d j, OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,j])
    (OracleProgram.truthValue (enabled i d j))
  labelProgram : ∃ p : M, ∀ i d j, OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,j]) (label i d j)
  valid : ∀ i d j, enabled i d j → Valid (label i d j)

namespace Presentation
variable {Z : Set M}

def Component (P : Presentation Z) (i : M) (Y : Set M) : Prop :=
  ¬ ∀ d, ∃ j, P.enabled i d j ∧ PrefixSet (P.label i d j) Y

def Strict (P : Presentation Z) : Prop :=
  ∀ i d d' j', d ≤ d' → P.enabled i d' j' →
    ∃ j, P.enabled i d j ∧ Prefix (P.label i d j) (P.label i d' j')

def Measure (P : Presentation Z) : Prop :=
  ∀ (i d a b : M), 0 < a → 0 < b → ∃ (L D N : M), D < exp2 (exp2 L) ∧
    (∀ x < exp2 L, bitM D x = 1 → ∃ j < N, P.enabled i d j ∧ Prefix (P.label i d j) (BinaryString.mk L x)) ∧
    b * (exp2 i * exp2 L) < b * (exp2 i * cardMask (exp2 L) D + exp2 L) + a * exp2 i * exp2 L

end Presentation

noncomputable def entryTest : UniformOraclePredicate.{u} 4 :=
  let s : UniformBoundedFunction.{u} 4 := (UniformBoundedFunction.var 3).unpairLeft
  let t : UniformBoundedFunction.{u} 4 := (UniformBoundedFunction.var 3).unpairRight.unpairLeft
  let A : UniformBoundedFunction.{u} 4 := (UniformBoundedFunction.var 3).unpairRight.unpairRight
  (UniformOraclePredicate.arithmetic (Uniform.valid s)).and
    ((OracleProgram.levelRunPredicate.comp ![.var 0,.var 1,.var 2,Uniform.length s,t,A]).and
       (.arithmetic (.eq (A.bit (Uniform.value s)) (.const 0))))

def Entry (e : M) (Z : Set M) (i d j : M) : Prop :=
  let s := mUnpair1 j
  let q := mUnpair2 j
  Valid s ∧ OracleProgram.LevelRun Z e i d (length s) (mUnpair1 q) (mUnpair2 q) ∧
    bitM (mUnpair2 q) (value s) = 0

private theorem entryTest_spec (e : M) (Z : Set M) (i d j : M) :
    entryTest.eval Z ![e,i,d,j] ↔ Entry e Z i d j := by
  simp only [entryTest,UniformOraclePredicate.eval_and,UniformOraclePredicate.eval_arithmetic,
    UniformOraclePredicate.eval_comp,OracleProgram.eval_levelRunPredicate,
    UniformBoundedPredicate.eval_eq,Uniform.eval_valid,Uniform.eval_value,
    UniformBoundedFunction.eval_const,UniformBoundedFunction.eval_bit,Nat.cast_zero]
  rfl

theorem flag_correct :
    ∃ C : UniformBoundedFunction.{u} 1, ∀ {M : Type u} [ExpArith M] (Z : Set M)
      (_ : ModelsOracleISigma 1 M Z) (e i d j : M), OracleProgram.Computes Z (C.eval ![e])
        (OracleProgram.packInputs ![i,d,j]) (OracleProgram.truthValue (Entry e Z i d j)) := by
  obtain ⟨C,spec⟩ := OracleProgram.exists_bounded_decider (p := 1) (q := 3) entryTest.{u}.formula entryTest.delta0
  refine ⟨C,fun {M} _ Z hi e i d j => ?_⟩
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  have v : Fin.append ![e] ![i,d,j] = ![e,i,d,j] := by ext k; fin_cases k <;> rfl
  have ok := spec Z hi ![e] ![i,d,j]
  rw [v,entryTest.holds_iff h0,entryTest_spec] at ok
  exact ok

noncomputable def fromTree (e : M) (Z : Set M) (hi : ModelsOracleISigma 1 M Z) : Presentation Z where
  enabled := Entry e Z
  label := fun _ _ j => mUnpair1 j
  flagProgram := ⟨(flag_correct.{u}).choose.eval ![e],(flag_correct.{u}).choose_spec Z hi e⟩
  labelProgram := by
    have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
    refine ⟨OracleProgram.node 5 (OracleProgram.node 6 (OracleProgram.node 6 OracleProgram.inputCode)),?_⟩
    intro i d j
    have eval := (((OracleProgram.computes_input h0 Z (mPair i (mPair d j))).unpairRight h0).unpairRight h0).unpairLeft h0
    have eqp : OracleProgram.packInputs ![i,d,j] = mPair i (mPair d j) := rfl
    rw [eqp]
    simpa only [mUnpair2_mPair h0] using eval
  valid := fun _ _ _ r => r.1

private theorem emit (h0 : ModelsISigma 0 M ∅) {Z : Set M} {e i d L t A x : M}
    (run : OracleProgram.LevelRun Z e i d L t A) (hx : x < exp2 L) (bit : bitM A x = 0) :
    Entry e Z i d (mPair (mk L x) (mPair t A)) := by
  simpa only [Entry,mUnpair1_mPair h0,mUnpair2_mPair h0,length_mk h0,value_mk h0] using
    And.intro (valid_mk h0 hx) (And.intro run bit)

private theorem entry_iff {Z : Set M} (hi : ModelsOracleISigma 1 M Z) {e : M}
    (test : TreeTest e Z) (i d s : M) :
    (∃ j, Entry e Z i d j ∧ mUnpair1 j = s) ↔ Valid s ∧ ¬TreeUnion e Z i d s := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  constructor
  · rintro ⟨j,⟨valid,run,bit⟩,rfl⟩
    refine ⟨valid,fun h => ?_⟩
    have one := ((run.correct h0).2 _ valid).mpr ((mk_length_value h0 _) ▸ h)
    exact zero_ne_one (bit.symm.trans one)
  · rintro ⟨hs,out⟩
    obtain ⟨t,A,run⟩ := OracleProgram.exists_levelRun hi test.1 i d (length s)
    have hbit : bitM A (value s) = 0 := (bitM_eq_zero_or_one h0 _ _).resolve_right fun one =>
      out (by simpa only [mk_length_value h0] using (((run.correct h0).2 _ hs).mp one))
    refine ⟨mPair s (mPair t A),?_,mUnpair1_mPair h0 ..⟩
    have h := emit h0 run hs hbit
    rwa [mk_length_value h0] at h

theorem fromTree_strict {Z : Set M} (hi : ModelsOracleISigma 1 M Z) {e : M} (test : TreeTest e Z) :
    (fromTree e Z hi).Strict := by
  intro i d d' j' le en
  obtain ⟨vs,out⟩ := (entry_iff hi test i d' _).mp ⟨j',en,rfl⟩
  obtain ⟨j,ej,eqv⟩ := (entry_iff hi test i d _).mpr ⟨vs,fun h => out (h.mono le)⟩
  refine ⟨j,ej,?_⟩
  change Prefix (mUnpair1 j) (mUnpair1 j')
  rw [eqv]
  exact prefix_refl vs

theorem same_components {S : Set (Set M)} (rca : ModelsRCA0 M S) {e : M} {Z Y : Set M}
    (hZ : Z ∈ S) (hY : Y ∈ S) (test : TreeTest e Z) (i : M) :
    (fromTree e Z (oracleISigma_of_rca0 rca hZ)).Component i Y ↔ ∃ j, IsPath (ProgramTree e Z i j) Y := by
  classical
  let hi : ModelsOracleISigma 1 M Z := oracleISigma_of_rca0 rca hZ
  have row (d : M) : (¬ ∃ j, Entry e Z i d j ∧ PrefixSet (mUnpair1 j) Y) ↔
      IsPath (TreeUnion e Z i d) Y := by
    constructor
    · intro no
      refine ⟨amenable_of_rca0 rca hY,fun s ps => ?_⟩
      by_contra bad
      obtain ⟨j,ej,eqv⟩ := (entry_iff hi test i d s).mpr ⟨ps.1,bad⟩
      exact no ⟨j,ej,eqv ▸ ps⟩
    · rintro path ⟨j,ej,ps⟩
      exact ((entry_iff hi test i d _).mp ⟨j,ej,rfl⟩).2 (path.2 _ ps)
  change (¬∀ d, ∃ j, Entry e Z i d j ∧ PrefixSet (mUnpair1 j) Y) ↔ _
  simp only [not_forall]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨j,_,p⟩ := (bounded_union_paths rca hZ hY test i d).mp ((row d).mp hd)
    exact ⟨j,p⟩
  · rintro ⟨j,p⟩
    exact ⟨j,(row j).mpr ((bounded_union_paths rca hZ hY test i j).mpr ⟨j,ExpArith.lt_add_one _,p⟩)⟩

theorem fromTree_measure {Z : Set M} (hi : ModelsOracleISigma 1 M Z) {e : M} (test : TreeTest e Z) :
    (fromTree e Z hi).Measure := by
  intro i d a b ha _hb
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  obtain ⟨L,A,level,small⟩ := test.2.2 i d
  obtain ⟨t,B,run⟩ := OracleProgram.exists_levelRun hi test.1 i d L
  have pred : Delta0Definable (fun v : Fin 1 → M => bitM A (v 0) = 0) :=
    (Delta0Function.bit h0 (.const A) (.var 0)).eq (.const 0)
  obtain ⟨D,hd,bits⟩ := pred.exists_bitmask h0 (exp2 L)
  obtain ⟨F,_,card,full⟩ := exists_full_mask h0 (exp2 L)
  have part : cardMask (exp2 L) A + cardMask (exp2 L) D = exp2 L := by
    refine (cardMask_partition h0 (exp2 L) F A D ?_).trans card
    intro x hx
    have eqv : bitM D x = 1 ↔ bitM A x = 0 := bits x hx
    rw [full _ hx]
    rcases bitM_eq_zero_or_one h0 A x with h | h <;>
      rcases bitM_eq_zero_or_one h0 D x with h' | h' <;> simp_all
  let N := mPair (mk L (exp2 L)) (mPair t B) + 1
  refine ⟨L,D,N,hd,?_,?_⟩
  · intro x hx win
    have zer : bitM A x = 0 := (bits x hx).mp win
    have hB : bitM B x = 0 := (bitM_eq_zero_or_one h0 _ _).resolve_right fun one => by
      have hA := (level.2 x hx).mpr (((run.correct h0).2 x hx).mp one)
      exact zero_ne_one (zer.symm.trans hA)
    refine ⟨mPair (mk L x) (mPair t B),?_,emit h0 run hx hB,?_⟩
    · exact (mPair_mono_left h0 (mPair_mono_right h0 hx.le)).trans_lt (ExpArith.lt_add_one _)
    · change Prefix (mUnpair1 (mPair (mk L x) (mPair t B))) (mk L x)
      rw [mUnpair1_mPair h0]
      exact prefix_refl (valid_mk h0 hx)
  · have cover : exp2 i * exp2 L ≤ exp2 i * cardMask (exp2 L) D + exp2 L := calc
      exp2 i * exp2 L = exp2 i * cardMask (exp2 L) A + exp2 i * cardMask (exp2 L) D :=
        (congrArg (exp2 i * ·) part.symm).trans (mul_add ..)
      _ ≤ _ := by rw [add_comm]; exact add_le_add le_rfl small
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left cover zero_le)
      (lt_add_of_pos_right _ (mul_pos (mul_pos ha (exp2_pos _)) (exp2_pos _)))

theorem measure_conventions {S : Set (Set M)} (rca : ModelsRCA0 M S) {e : M} {Z : Set M}
    (hZ : Z ∈ S) (test : TreeTest e Z) :
    ∃ P : Presentation Z, P.Strict ∧ P.Measure ∧ ∀ Y ∈ S, ∀ i,
      P.Component i Y ↔ ∃ j, IsPath (ProgramTree e Z i j) Y := by
  let hi : ModelsOracleISigma 1 M Z := oracleISigma_of_rca0 rca hZ
  exact ⟨fromTree e Z hi,fromTree_strict hi test,fromTree_measure hi test,
    fun _ hY => same_components rca hZ hY test⟩

def Random (Y Z : Set M) : Prop :=
  ∀ P : Presentation Z, P.Strict → P.Measure → ∃ i, ¬P.Component i Y

theorem random_implies_source {S : Set (Set M)} (rca : ModelsRCA0 M S) {Y Z : Set M}
    (hY : Y ∈ S) (hZ : Z ∈ S) (h : Random Y Z) : SourceRandom Y Z := by
  intro e test
  obtain ⟨P,strict,density,comp⟩ := measure_conventions rca hZ test
  obtain ⟨i,avoid⟩ := h P strict density
  exact ⟨i,fun j path => avoid ((comp Y hY i).mpr ⟨j,path⟩)⟩

end Pigeonhole_Principle.HalfMeasureTrees.ADR
