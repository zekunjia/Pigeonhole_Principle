module

public import Pigeonhole_Principle.DescendingSearch
public import Pigeonhole_Principle.OccurrenceFixedPoint
public import Pigeonhole_Principle.JumpOccurrence
public import Pigeonhole_Principle.SeparatorCodedAppends

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

open ExpArith SeparatorDiagonal

universe u

variable {M : Type u} [ExpArith M]

noncomputable def output (s : M) : CodedList M :=
  let list := mUnpair1 (mUnpair2 s)
  ⟨mUnpair1 list,mUnpair1 (mUnpair2 list),mUnpair2 (mUnpair2 list)⟩

private noncomputable def listCode {r : ℕ} (s : UniformBoundedFunction.{u} r) :=
  s.unpairRight.unpairLeft

private noncomputable def entry {r : ℕ} (s i : UniformBoundedFunction.{u} r) :=
  UniformBoundedFunction.seq (listCode s).unpairRight.unpairLeft
    (listCode s).unpairRight.unpairRight i

private noncomputable def occursTest : UniformOraclePredicate.{u} 2 :=
  (UniformOraclePredicate.arithmetic (UniformBoundedPredicate.eq
    (entry (.var 0) (.var 2)) (.var 1))).exBound (listCode (.var 0)).unpairLeft

private noncomputable def prefixTest : UniformOraclePredicate.{u} 2 :=
  (UniformOraclePredicate.arithmetic (UniformBoundedPredicate.le
    (listCode (.var 0)).unpairLeft (listCode (.var 1)).unpairLeft)).and
  ((UniformOraclePredicate.arithmetic (UniformBoundedPredicate.eq
    (entry (.var 1) (.var 2)) (entry (.var 0) (.var 2)))).allBound
    (listCode (.var 0)).unpairLeft)

private theorem occursTest_spec (Z : Set M) (s q : M) :
    occursTest.eval Z ![s,q] ↔ (output s).Occurs q := by
  rw [occursTest,UniformOraclePredicate.eval_exBound]
  rfl

private theorem prefixTest_spec (Z : Set M) (s t : M) :
    prefixTest.eval Z ![s,t] ↔ (output s).Prefix (output t) := Iff.rfl

structure ProofSearch where
  first : UniformOraclePredicate.{u} 2
  more : UniformOraclePredicate.{u} 3

namespace ProofSearch

variable (S : ProofSearch.{u})

def Starts (Z : Set M) (e x : M) : Prop :=
  S.first.eval Z ![e,x] ∧ ∀ y < x, ¬S.first.eval Z ![e,y]

def Candidate (Z : Set M) (e x y : M) : Prop :=
  (output x).Prefix (output y) ∧ S.more.eval Z ![e,x,y]

private noncomputable def startsTest : UniformOraclePredicate.{u} 2 :=
  S.first.and (((S.first.comp ![.var 0,.var 2]).not).allBound (.var 1))

private noncomputable def candidateTest : UniformOraclePredicate.{u} 3 :=
  (prefixTest.comp ![.var 1,.var 2]).and S.more

private noncomputable def nextTest : UniformOraclePredicate.{u} 3 :=
  let eligible := (UniformOraclePredicate.arithmetic (UniformBoundedPredicate.lt
    (UniformBoundedFunction.var 2).unpairLeft (UniformBoundedFunction.var 1).unpairLeft)).and S.candidateTest
  eligible.and (((eligible.comp ![.var 0,.var 1,.var 3]).not).allBound (.var 2))

private theorem comp₂ {r : ℕ} (P : UniformOraclePredicate.{u} 2)
    (f g : UniformBoundedFunction.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.comp ![f,g]).eval Z v ↔ P.eval Z ![f.eval v,g.eval v] := by
  rw [UniformOraclePredicate.eval_comp]
  apply iff_of_eq
  apply congrArg (P.eval Z)
  ext j; fin_cases j <;> rfl

private theorem comp₃ {r : ℕ} (P : UniformOraclePredicate.{u} 3)
    (f g h : UniformBoundedFunction.{u} r) (Z : Set M) (v : Fin r → M) :
    (P.comp ![f,g,h]).eval Z v ↔ P.eval Z ![f.eval v,g.eval v,h.eval v] := by
  rw [UniformOraclePredicate.eval_comp]
  apply iff_of_eq
  apply congrArg (P.eval Z)
  ext j; fin_cases j <;> rfl

private theorem startsTest_spec (Z : Set M) (e x : M) :
    S.startsTest.eval Z ![e,x] ↔ S.Starts Z e x := by
  simp only [startsTest, Starts, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_allBound, UniformOraclePredicate.eval_not, comp₂]
  rfl

private theorem candidateTest_spec (Z : Set M) (e x y : M) :
    S.candidateTest.eval Z ![e,x,y] ↔ S.Candidate Z e x y := Iff.rfl

private theorem nextTest_spec (Z : Set M) (e x y : M) :
    S.nextTest.eval Z ![e,x,y] ↔ SearchStep (S.Candidate Z e) x y := by
  simp only [nextTest, SearchStep, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_allBound, UniformOraclePredicate.eval_not, comp₃, candidateTest_spec]
  simp [fragmentRank]

def Occurs (Z : Set M) (e q : M) : Prop :=
  ∃ n w s : M, S.Starts Z e (seqAt w s 0) ∧
    SearchHistory (SearchStep (S.Candidate Z e)) (seqAt w s 0) n w s ∧ (output (seqAt w s n)).Occurs q

private noncomputable def stateAt {r : ℕ} (run i : UniformBoundedFunction.{u} r) :=
  UniformBoundedFunction.seq run.unpairRight.unpairLeft run.unpairRight.unpairRight i

private noncomputable def runTest : UniformOraclePredicate.{u} 3 :=
  ((S.startsTest.comp ![.var 0,stateAt (.var 2) (.const 0)]).and
    ((S.nextTest.comp ![.var 0,stateAt (.var 2) (.var 3),
       stateAt (.var 2) ((.var 3 : UniformBoundedFunction 4).add (.const 1))]).allBound
      (UniformBoundedFunction.var 2).unpairLeft)).and
    (occursTest.comp ![stateAt (.var 2) (UniformBoundedFunction.var 2).unpairLeft,.var 1])

private theorem runTest_spec (Z : Set M) (e q r : M) :
    S.runTest.eval Z ![e,q,r] ↔
      let n := mUnpair1 r
      let w := mUnpair1 (mUnpair2 r)
      let s := mUnpair2 (mUnpair2 r)
      S.Starts Z e (seqAt w s 0) ∧
        (∀ i < n, SearchStep (S.Candidate Z e) (seqAt w s i) (seqAt w s (i+1))) ∧
        (output (seqAt w s n)).Occurs q := by
  dsimp only
  change (_ ∧ _) ∧ (occursTest.comp _).eval Z _ ↔ _
  rw [and_assoc]
  apply and_congr
  · rw [comp₂, S.startsTest_spec]
    simp [stateAt]
  apply and_congr
  · rw [UniformOraclePredicate.eval_allBound]
    apply forall_congr' ; intro i
    apply forall_congr' ; intro _
    rw [comp₃, S.nextTest_spec]
    simp [stateAt]
  rw [comp₂, occursTest_spec]
  rfl

private theorem exists_runTest_iff (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (e q : M) :
    (∃ r, S.runTest.eval Z ![e,q,r]) ↔ S.Occurs Z e q := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨first,steps,occ⟩ := (S.runTest_spec Z e q r).mp h
    exact ⟨_,_,_,first,⟨rfl,steps⟩,occ⟩
  · rintro ⟨n,w,s,first,steps,occ⟩
    refine ⟨mPair n (mPair w s),(S.runTest_spec Z e q _).mpr ?_⟩
    simpa only [mUnpair1_mPair hI0,mUnpair2_mPair hI0] using And.intro first (And.intro steps.2 occ)

theorem exists_self_referential_occurrence (H : UniformBoundedPredicate.{u} 2) :
    ∃ code : UniformBoundedFunction.{u} 0, ∃ occ : FOFormula 1, occ.IsSigma 2 ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M) (q : M),
        let e := code.eval (Fin.elim0 : Fin 0 → M)
        (FOHolds occ ![q] ↔ SelfApplication e q) ∧
        (SelfApplication e q ↔ S.Occurs {x | ∃ z, H.eval ![x,z]} e q) := by
  obtain ⟨body,hbody,bodySpec⟩ := exists_sigmaTwo_search_body H S.runTest
  obtain ⟨code,occ,hocc,h⟩ := exists_occurrence_fixed_point body hbody
  refine ⟨code,occ,hocc,?_⟩
  intro M _ hI q
  obtain ⟨h₁,h₂⟩ := h M hI q
  exact ⟨h₁,h₂.trans ((bodySpec hI _ q).trans (S.exists_runTest_iff
    ((modelsFirstOrderISigma_iff 0 M).mp hI.zero) _ _ _))⟩

private theorem oracleDefinable {r : ℕ} (H : UniformBoundedPredicate.{u} 2)
    (P : UniformOraclePredicate.{u} r) (hPA : ModelsFirstOrderPA M) :
    FirstOrderDefinable (fun v : Fin r → M => P.eval {x | ∃ z, H.eval ![x,z]} v) := by
  obtain ⟨φ,_,hφ⟩ := exists_sigmaTwo_oracle_formula H P
  exact (FirstOrderDefinable.of_formula φ).congr (hφ (hPA.isSigma 1))

private theorem output_mono (H : UniformBoundedPredicate.{u} 2)
    (hPA : ModelsFirstOrderPA M) {e start n w s : M}
    (run : SearchHistory (SearchStep (S.Candidate {x | ∃ z, H.eval ![x,z]} e)) start n w s)
    {i q : M} (initial : (output (seqAt w s i)).Occurs q) :
    ∀ j, i ≤ j → j ≤ n → (output (seqAt w s j)).Occurs q := by
  let Z : Set M := {x | ∃ z, H.eval ![x,z]}
  have hd : FirstOrderDefinable (fun v : Fin 1 → M => (output (seqAt w s (v 0))).Occurs q) := by
    have d := (oracleDefinable H occursTest hPA).comp
      ![fun v : Fin 1 → M => seqAt w s (v 0),fun _ => q] (by
        intro k; fin_cases k
        · exact .of_delta0 (.seqEntry hPA.isSigma0 (.const w) (.const s) (.var 0))
        · exact .const q)
    exact d.congr (fun v => occursTest_spec Z (seqAt w s (v 0)) q)
  have guard : FirstOrderDefinable (fun v : Fin 1 → M =>
      i ≤ v 0 → v 0 ≤ n → (output (seqAt w s (v 0))).Occurs q) :=
    (FirstOrderDefinable.of_delta0 ((Delta0Function.const i).le (.var 0))).imp
      ((FirstOrderDefinable.of_delta0 ((Delta0Function.var 0).le (.const n))).imp hd)
  apply guard.induction hPA
  · intro hi _
    rw [le_antisymm hi zero_le] at initial
    exact initial
  intro j ih hi hn
  rcases lt_or_eq_of_le hi with h | h
  · have hjn := add_one_le_iff.mp hn
    have old := ih (lt_add_one_iff.mp h) hjn.le
    obtain ⟨k,hk,he⟩ := old
    have hp := (run.2 j hjn).1.2.1
    exact ⟨k,hk.trans_le hp.1,(hp.2 k hk).trans he⟩
  · rw [← h]; exact initial

private theorem starts_unique {Z : Set M} {e x y : M}
    (h₁ : S.Starts Z e x) (h₂ : S.Starts Z e y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (h₂.2 x h h₁.1).elim
  · exact h
  · exact (h₁.2 y h h₂.1).elim

theorem exists_coded_outcome (H : UniformBoundedPredicate.{u} 2)
    (hPA : ModelsFirstOrderPA M) (e : M) :
    let Z : Set M := {x | ∃ z, H.eval ![x,z]}
    ∃ out : CodedList M, (∀ q, S.Occurs Z e q ↔ out.Occurs q) ∧
      ((out.len = 0 ∧ ∀ x, ¬S.first.eval Z ![e,x]) ∨
        ∃ n w s, S.Starts Z e (seqAt w s 0) ∧
          SearchHistory (SearchStep (S.Candidate Z e)) (seqAt w s 0) n w s ∧
          out = output (seqAt w s n) ∧
          ∀ y, fragmentRank y < fragmentRank (seqAt w s n) → ¬S.Candidate Z e (seqAt w s n) y) := by
  let Z : Set M := {x | ∃ z, H.eval ![x,z]}
  change ∃ out : CodedList M, (∀ q, S.Occurs Z e q ↔ out.Occurs q) ∧ _
  by_cases firstExists : ∃ x, S.first.eval Z ![e,x]
  · have hd : FirstOrderDefinable (fun v : Fin 1 → M => S.first.eval Z ![e,v 0]) := by
      have d := (oracleDefinable H S.first hPA).comp ![fun _ : Fin 1 → M => e,fun v => v 0]
        (by intro k; fin_cases k
            · exact .const _
            · exact .var 0)
      apply d.congr
      intro v
      apply iff_of_eq
      apply congrArg (S.first.eval Z)
      ext i; fin_cases i <;> rfl
    obtain ⟨start,hstart,hmin⟩ := hd.exists_least hPA firstExists
    have starts : S.Starts Z e start := ⟨hstart,hmin⟩
    have check : FirstOrderDefinable (fun v : Fin 2 → M => S.Candidate Z e (v 0) (v 1)) := by
      have d := (oracleDefinable H S.candidateTest hPA).comp
        ![fun _ : Fin 2 → M => e,fun v => v 0,fun v => v 1]
        (by intro k; fin_cases k
            · exact .const _
            · exact .var 0
            · exact .var 1)
      apply d.congr
      intro v
      apply Iff.trans _ (S.candidateTest_spec Z e (v 0) (v 1))
      apply iff_of_eq
      apply congrArg (S.candidateTest.eval Z)
      ext i; fin_cases i <;> rfl
    obtain ⟨n,w,s,run,stop⟩ := exists_exhausted_fragment_search hPA start check
    have starts' : S.Starts Z e (seqAt w s 0) := run.1 ▸ starts
    have run' : SearchHistory (SearchStep (S.Candidate Z e)) (seqAt w s 0) n w s := ⟨rfl, run.2⟩
    refine ⟨output (seqAt w s n),?_,.inr ⟨n,w,s,starts',run',rfl,stop⟩⟩
    intro q
    constructor
    · rintro ⟨m,u,r,otherStart,other,member⟩
      have eqStart := S.starts_unique otherStart starts
      have other' : SearchHistory (SearchStep (S.Candidate Z e)) start m u r := ⟨eqStart,other.2⟩
      have deterministic : ∀ (x y z : M), SearchStep (S.Candidate Z e) x y →
          SearchStep (S.Candidate Z e) x z → y = z := fun _ _ _ hy hz => SearchStep.functional hy hz
      have agree := SearchHistory.agree hPA deterministic other' run
      have bounded : m ≤ n := by
        by_contra! h
        have tooFar := other.2 n h
        rw [agree n h.le le_rfl] at tooFar
        exact (stop _ tooFar.1.1) tooFar.1.2
      rw [agree m le_rfl bounded] at member
      exact S.output_mono H hPA run member n bounded le_rfl
    · intro member
      exact ⟨n,w,s,starts',run',member⟩
  · refine ⟨⟨0,0,0⟩,?_,.inl ⟨rfl,fun x h => firstExists ⟨x,h⟩⟩⟩
    intro q
    constructor
    · rintro ⟨n,w,s,h,_,_⟩
      exact (firstExists ⟨_,h.1⟩).elim
    · rintro ⟨j,hj,_⟩
      exact (not_lt_of_ge (zero_le : (0:M) ≤ j) hj).elim

theorem exists_finite_occurrence_formula (H : UniformBoundedPredicate.{u} 2) :
    ∃ code : UniformBoundedFunction.{u} 0, ∃ occ : FOFormula 1, occ.IsSigma 2 ∧
      ∀ (M : Type u) [ExpArith M] (_hPA : ModelsFirstOrderPA M),
        let e := code.eval (Fin.elim0 : Fin 0 → M)
        ∃ s : CodedList M, ∀ q, (FOHolds occ ![q] ↔ s.Occurs q) ∧
          (SelfApplication e q ↔ S.Occurs {x | ∃ z, H.eval ![x,z]} e q) := by
  obtain ⟨code,occ,hocc,h⟩ := S.exists_self_referential_occurrence H
  refine ⟨code,occ,hocc,?_⟩
  intro M _ hPA
  obtain ⟨s,hs,_⟩ := S.exists_coded_outcome H hPA (code.eval Fin.elim0)
  refine ⟨s,fun q => ?_⟩
  obtain ⟨a,b⟩ := h M (hPA.isSigma 1) q
  exact ⟨a.trans (b.trans (hs q)),b⟩

end ProofSearch

end Pigeonhole_Principle.UniversalSequence
