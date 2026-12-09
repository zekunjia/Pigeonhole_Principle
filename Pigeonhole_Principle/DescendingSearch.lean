module

public import Pigeonhole_Principle.FirstOrderDefinableFunctions
public import Pigeonhole_Principle.DefinablePiecewise
public import Pigeonhole_Principle.UnpairDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

open ExpArith

universe u
variable {M : Type u} [ExpArith M]

noncomputable def fragmentRank (x : M) : M := mUnpair1 x

def SearchHistory (step : M → M → Prop) (start n width states : M) : Prop :=
  seqAt width states 0 = start ∧
  ∀ i < n, step (seqAt width states i) (seqAt width states (i+1))

private theorem reached_definable (hI0 : ModelsISigma 0 M ∅) (start : M)
    {step : M → M → Prop} (hstep : FirstOrderDefinable (fun v : Fin 2 → M => step (v 0) (v 1))) :
    FirstOrderDefinable (fun v : Fin 1 → M => ∃ n w s,
      SearchHistory step start n w s ∧ fragmentRank (seqAt w s n) = v 0) := by
  have prev : Delta0Function (fun v : Fin 5 → M => seqAt (v 2) (v 3) (v 4)) :=
    .seqEntry hI0 (.var 2) (.var 3) (.var 4)
  have next : Delta0Function (fun v : Fin 5 → M => seqAt (v 2) (v 3) (v 4+1)) :=
    .seqEntry hI0 (.var 2) (.var 3) ((Delta0Function.var 4).add (.const 1))
  have steps : FirstOrderDefinable (fun v : Fin 5 → M =>
    step (seqAt (v 2) (v 3) (v 4)) (seqAt (v 2) (v 3) (v 4+1))) :=
    hstep.comp ![_,_] (by intro j; fin_cases j
                          · exact .of_delta0 prev
                          · exact .of_delta0 next)
  have test : FirstOrderDefinable (fun v : Fin 5 → M => v 4 < v 1) :=
    .of_delta0 ((Delta0Function.var 4).lt (.var 1))
  have every : FirstOrderDefinable (fun v : Fin 4 → M =>
      ∀ i < v 1, step (seqAt (v 2) (v 3) i) (seqAt (v 2) (v 3) (i+1))) :=
    (test.imp steps).all.congr (fun _ => Iff.rfl)
  have init : FirstOrderDefinable (fun v : Fin 4 → M => seqAt (v 2) (v 3) 0 = start) :=
    .of_delta0 ((Delta0Function.seqEntry hI0 (.var 2) (.var 3) (.const 0)).eq (.const start))
  have last : FirstOrderDefinable (fun v : Fin 4 → M => fragmentRank (seqAt (v 2) (v 3) (v 1)) = v 0) :=
    .of_delta0 ((Delta0Function.unpairLeft hI0 (.seqEntry hI0 (.var 2) (.var 3) (.var 1))).eq (.var 0))
  exact (((init.and every).and last).ex.ex.ex).congr (fun _ => Iff.rfl)

theorem SearchHistory.extend (hI0 : ModelsISigma 0 M ∅) {step : M → M → Prop}
    {start n w s y : M} (run : SearchHistory step start n w s)
    (hy : step (seqAt w s n) y) :
    ∃ w' s', SearchHistory step start (n+1) w' s' ∧ seqAt w' s' (n+1) = y := by
  classical
  let f (v : Fin 1 → M) := if v 0 ≤ n then seqAt w s (v 0) else y
  have hf : Delta0Function f := .ite ((Delta0Function.var 0).le (.const n))
    (.seqEntry hI0 (.const w) (.const s) (.var 0)) (.const y)
  obtain ⟨w',s',_,bits⟩ := hf.exists_interval_code hI0 ((n+1)+1)
  have old (i : M) (hi : i ≤ n) : seqAt w' s' i = seqAt w s i :=
    (bits i (hi.trans_lt ((ExpArith.lt_add_one n).trans (ExpArith.lt_add_one _)))).trans (ite_eq_left hi)
  have last := (bits (n+1) (ExpArith.lt_add_one _)).trans (ite_eq_right (not_le.mpr (ExpArith.lt_add_one n)))
  refine ⟨w',s',⟨(old 0 zero_le).trans run.1,?_⟩,last⟩
  intro i hi
  have hle := lt_add_one_iff.mp hi
  rw [old i hle]
  rcases lt_or_eq_of_le hle with hl | rfl
  · rw [old _ (add_one_le_iff.mpr hl)]
    exact run.2 i hl
  · rwa [last]

theorem exists_terminal_search_history (hPA : ModelsFirstOrderPA M)
    (start : M) {step : M → M → Prop}
    (hstep : FirstOrderDefinable (fun v : Fin 2 → M => step (v 0) (v 1)))
    (decreases : ∀ x y, step x y → fragmentRank y < fragmentRank x) :
    ∃ n w s, SearchHistory step start n w s ∧ ∀ y, ¬step (seqAt w s n) y := by
  let reached (v : Fin 1 → M) := ∃ n w s, SearchHistory step start n w s ∧
    fragmentRank (seqAt w s n) = v 0
  have hd : FirstOrderDefinable reached := reached_definable hPA.isSigma0 start hstep
  obtain ⟨w,s,_,hs⟩ := (Delta0Function.const (n := 1) start).exists_interval_code hPA.isSigma0 1
  have h0 : seqAt w s 0 = start := hs 0 zero_lt_one
  have hi : ∃ a : M, reached ![a] :=
    ⟨fragmentRank start,0,w,s,⟨h0,fun _ h => (not_lt_of_ge zero_le h).elim⟩,congrArg fragmentRank h0⟩
  obtain ⟨a,⟨n,w,s,hr,he⟩,least⟩ := hd.exists_least hPA hi
  refine ⟨n,w,s,hr,?_⟩
  intro y hy
  obtain ⟨w',s',run,hl⟩ := hr.extend hPA.isSigma0 hy
  exact least (fragmentRank y) ((decreases _ _ hy).trans_le (le_of_eq he))
    ⟨n+1,w',s',run,congrArg fragmentRank hl⟩

def SearchStep (candidate : M → M → Prop) (x y : M) : Prop :=
  (fragmentRank y < fragmentRank x ∧ candidate x y) ∧
    ∀ z < y, ¬(fragmentRank z < fragmentRank x ∧ candidate x z)

theorem SearchStep.functional {candidate : M → M → Prop} {x y z : M}
    (hy : SearchStep candidate x y) (hz : SearchStep candidate x z) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · exact (hz.2 y h hy.1).elim
  · exact h
  · exact (hy.2 z h hz.1).elim

private theorem admissible_definable (hI0 : ModelsISigma 0 M ∅)
    {candidate : M → M → Prop} (eligible : FirstOrderDefinable (fun v : Fin 2 → M => candidate (v 0) (v 1))) :
    FirstOrderDefinable (fun v : Fin 2 → M =>
      fragmentRank (v 1) < fragmentRank (v 0) ∧ candidate (v 0) (v 1)) :=
  (FirstOrderDefinable.of_delta0 ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.unpairLeft hI0 (.var 0)))).and eligible

theorem searchStep_definable (hI0 : ModelsISigma 0 M ∅)
    {candidate : M → M → Prop} (eligible : FirstOrderDefinable (fun v : Fin 2 → M => candidate (v 0) (v 1))) :
    FirstOrderDefinable (fun v : Fin 2 → M => SearchStep candidate (v 0) (v 1)) := by
  let a := admissible_definable hI0 eligible
  have prior := a.reindex (![0,2] : Fin 2 → Fin 3)
  have ltDef : FirstOrderDefinable (fun v : Fin 3 → M => v 2 < v 1) :=
    .of_delta0 ((Delta0Function.var 2).lt (.var 1))
  exact (a.and (ltDef.imp prior.not).all).congr (fun _ => Iff.rfl)

theorem exists_exhausted_fragment_search (hPA : ModelsFirstOrderPA M) (start : M)
    {candidate : M → M → Prop} (eligible : FirstOrderDefinable (fun v : Fin 2 → M => candidate (v 0) (v 1))) :
    ∃ n w s, SearchHistory (SearchStep candidate) start n w s ∧
      ∀ y, fragmentRank y < fragmentRank (seqAt w s n) → ¬candidate (seqAt w s n) y := by
  obtain ⟨n,w,s,run,stop⟩ := exists_terminal_search_history hPA start
    (searchStep_definable hPA.isSigma0 eligible) (fun _ _ h => h.1.1)
  refine ⟨n,w,s,run,?_⟩
  let x := seqAt w s n
  have hd : FirstOrderDefinable (fun v : Fin 1 → M => fragmentRank (v 0) < fragmentRank x ∧ candidate x (v 0)) :=
    (admissible_definable hPA.isSigma0 eligible).comp ![fun _ => x,fun v => v 0]
      (by intro i; fin_cases i
          · exact .const x
          · exact .var 0)
  intro y hy hcy
  obtain ⟨z,hz,hmin⟩ := hd.exists_least hPA ⟨y,hy,hcy⟩
  exact stop z ⟨hz,hmin⟩

theorem SearchHistory.agree (hPA : ModelsFirstOrderPA M)
    {step : M → M → Prop} (det : ∀ x y z, step x y → step x z → y = z)
    {start n w s m u r : M} (left : SearchHistory step start n w s)
    (right : SearchHistory step start m u r) :
    ∀ i, i ≤ n → i ≤ m → seqAt w s i = seqAt u r i := by
  have d (W C : M) : Delta0Function (fun v : Fin 1 → M => seqAt W C (v 0)) :=
    .seqEntry hPA.isSigma0 (.const W) (.const C) (.var 0)
  have hd : FirstOrderDefinable (fun v : Fin 1 → M => v 0 ≤ n → v 0 ≤ m → seqAt w s (v 0) = seqAt u r (v 0)) :=
    .of_delta0 (((Delta0Function.var 0).le (.const n)).imp
      (((Delta0Function.var 0).le (.const m)).imp ((d w s).eq (d u r))))
  apply hd.induction hPA (fun _ _ => left.1.trans right.1.symm)
  intro i ih hn hm
  have hin := add_one_le_iff.mp hn
  have him := add_one_le_iff.mp hm
  have eqPrev := ih hin.le him.le
  exact det (seqAt w s i) _ _ (left.2 i hin) (eqPrev ▸ right.2 i him)

end Pigeonhole_Principle.UniversalSequence
