module

public import Pigeonhole_Principle.CodedSkolemCover
public import Pigeonhole_Principle.DefinablePiecewise
public import Pigeonhole_Principle.GroundSyntax

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith

universe u
variable {M : Type u} [ExpArith M]

private def Good (g : M → M → M → M) (n w s : M) : Prop :=
  ∀ i < n, seqAt w s i = g w s i

private theorem good_definable {g : M → M → M → M}
    (hg : FirstOrderFunction (fun v : Fin 3 → M ↦ g (v 0) (v 1) (v 2))) (hI0 : ModelsISigma 0 M ∅) :
    FirstOrderDefinable (fun v : Fin 3 → M ↦ Good g (v 0) (v 1) (v 2)) := by
  have bound : FirstOrderDefinable (fun v : Fin 4 → M ↦ v 3 < v 0) :=
    .of_delta0 ((Delta0Function.var 3).lt (.var 0))
  have hk : FirstOrderDefinable (fun v : Fin 4 → M ↦ g (v 1) (v 2) (v 3) = seqAt (v 1) (v 2) (v 3)) :=
    (FirstOrderDefinable.comp hg ![fun v : Fin 4 → M ↦ v 1, fun v ↦ v 2, fun v ↦ v 3,
      fun v ↦ seqAt (v 1) (v 2) (v 3)] (by
      intro j; fin_cases j
      · exact .var 1
      · exact .var 2
      · exact .var 3
      · exact .of_delta0 (.seq hI0 (.var 1) (.var 2) (.var 3)))).congr (fun _ ↦ Iff.rfl)
  exact (bound.imp hk).all.congr (fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm)

private theorem course_of_values (hPA : ModelsFirstOrderPA M) (g : M → M → M → M)
    (hg : FirstOrderFunction (fun v : Fin 3 → M ↦ g (v 0) (v 1) (v 2)))
    (causal : ∀ w s w' s' i, (∀ j < i, seqAt w s j = seqAt w' s' j) → g w s i = g w' s' i) :
    ∃ E : M → M, FirstOrderFunction (fun v : Fin 1 → M ↦ E (v 0)) ∧
      ∀ i, ∃ w s, (∀ j ≤ i, E j = seqAt w s j) ∧ E i = g w s i := by
  classical
  have good := good_definable hg hPA.isSigma0
  have allTables : ∀ n : M, ∃ w s, Good g n w s := by
    apply (good.ex.ex.congr (fun _ ↦ Iff.rfl)).induction hPA
    · exact ⟨0,0,fun _ h ↦ (not_lt_of_ge zero_le h).elim⟩
    · rintro i ⟨w,s,ok⟩
      let f (v : Fin 1 → M) := if v 0 < i then seqAt w s (v 0) else g w s i
      have hf : Delta0Function f := .ite ((Delta0Function.var 0).lt (.const i))
        (.seq hPA.isSigma0 (.const _) (.const _) (.var 0)) (.const _)
      obtain ⟨w',s',_,fill⟩ := hf.exists_interval_code hPA.isSigma0 (i+1)
      have old (j : M) (hj : j < i) : seqAt w' s' j = seqAt w s j :=
        (fill _ (hj.trans (ExpArith.lt_add_one _))).trans (ite_eq_left hj)
      refine ⟨w',s',fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (lt_add_one_iff.mp hj) with hj | heq
      · exact (old j hj).trans ((ok j hj).trans (causal w s w' s' j fun k hk ↦ (old k (hk.trans hj)).symm))
      · subst j
        exact (fill i (ExpArith.lt_add_one _)).trans ((ite_eq_right (lt_irrefl i)).trans
          (causal w s w' s' i fun j hj ↦ (old j hj).symm))
  have agree {a w s b w' s' : M} (h₁ : Good g a w s) (h₂ : Good g b w' s') :
      ∀ i < a, i < b → seqAt w s i = seqAt w' s' i := by
    by_contra! bad
    have hd : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 < a ∧ v 0 < b ∧ seqAt w s (v 0) ≠ seqAt w' s' (v 0)) :=
      .of_delta0 (((Delta0Function.var 0).lt (.const a)).and (((Delta0Function.var 0).lt (.const b)).and
        (((Delta0Function.seq hPA.isSigma0 (.const w) (.const s) (.var 0)).eq
          (.seq hPA.isSigma0 (.const w') (.const s') (.var 0))).not)))
    obtain ⟨i,⟨ha,hb,hne⟩,least⟩ := hd.exists_least hPA bad
    apply hne
    rw [h₁ _ ha,h₂ _ hb]
    exact causal _ _ _ _ _ fun j hj ↦ by
      by_contra ne
      exact least j hj ⟨hj.trans ha,hj.trans hb,ne⟩
  choose W S fill using allTables
  let E (i : M) := seqAt (W (i+1)) (S (i+1)) i
  have calc_eq {n w s i : M} (ok : Good g n w s) (hi : i < n) : E i = seqAt w s i :=
    agree (fill _) ok _ (ExpArith.lt_add_one _) hi
  have eqn : FirstOrderDefinable (fun v : Fin 4 → M ↦ Good g (v 0+1) (v 2) (v 3)) :=
    good.comp ![fun v : Fin 4 → M ↦ v 0+1,fun v ↦ v 2,fun v ↦ v 3] (by
      intro k; fin_cases k; exact (FirstOrderFunction.var 0).add (.const 1); exact .var 2; exact .var 3)
  have entry : FirstOrderDefinable (fun v : Fin 4 → M ↦ seqAt (v 2) (v 3) (v 0) = v 1) :=
    .of_delta0 ((Delta0Function.seq hPA.isSigma0 (.var 2) (.var 3) (.var 0)).eq (.var 1))
  refine ⟨E,((eqn.and entry).ex.ex).congr (fun v ↦ ?_), fun i ↦ ⟨W (i+1),S (i+1),
    fun j hj ↦ calc_eq (fill _) (lt_add_one_iff.mpr hj), fill _ i (ExpArith.lt_add_one _)⟩⟩
  change (∃ w s, Good g (v 0+1) w s ∧ seqAt w s (v 0) = v 1) ↔ E (v 0) = v 1
  exact ⟨fun ⟨w,s,h,he⟩ ↦ (calc_eq h (ExpArith.lt_add_one _)).trans he,
    fun he ↦ ⟨_,_,fill _,he⟩⟩

theorem function_ite {r : ℕ} {P : (Fin r → M) → Prop} {f g : (Fin r → M) → M}
    [DecidablePred P] (hP : FirstOrderDefinable P) (hf : FirstOrderFunction f) (hg : FirstOrderFunction g) :
    FirstOrderFunction (fun v ↦ if P v then f v else g v) := by
  have h := hP.reindex Fin.castSucc
  exact ((h.and hf).or (h.not.and hg)).congr (fun v ↦ by
    change (P (Fin.init v) ∧ f (Fin.init v) = v (Fin.last r) ∨
      ¬ P (Fin.init v) ∧ g (Fin.init v) = v (Fin.last r)) ↔ _
    by_cases hc : P (Fin.init v) <;> simp [hc])

open OracleProgram (tag data left right)

private noncomputable def advance (F : M → M → M → M) (w s i : M) : M :=
  if i = 0 then 0 else if tag i = 0 then data i else
    F (subM (tag i) 1) (seqAt w s (left i)) (seqAt w s (right i))

private theorem advance_def (hI0 : ModelsISigma 0 M ∅) {F : M → M → M → M}
    (hF : FirstOrderFunction (fun v : Fin 3 → M ↦ F (v 0) (v 1) (v 2))) :
    FirstOrderFunction (fun v : Fin 3 → M ↦ advance F (v 0) (v 1) (v 2)) := by
  have hd : Delta0Function (fun v : Fin 3 → M ↦ data (v 2)) :=
    .unpairRight hI0 ((Delta0Function.var 2).subM (.const 1))
  have ht : Delta0Function (fun v : Fin 3 → M ↦ tag (v 2)) :=
    .unpairLeft hI0 ((Delta0Function.var 2).subM (.const 1))
  have hl : Delta0Function (fun v : Fin 3 → M ↦ seqAt (v 0) (v 1) (left (v 2))) :=
    .seq hI0 (.var 0) (.var 1) (.unpairLeft hI0 hd)
  have hr : Delta0Function (fun v : Fin 3 → M ↦ seqAt (v 0) (v 1) (right (v 2))) :=
    .seq hI0 (.var 0) (.var 1) (.unpairRight hI0 hd)
  apply function_ite (.of_delta0 ((Delta0Function.var 2).eq (.const 0))) (.const 0)
  apply function_ite (.of_delta0 (ht.eq (.const 0))) (.of_delta0 hd)
  exact hF.comp ![fun v : Fin 3 → M ↦ subM (tag (v 2)) 1,
    fun v ↦ seqAt (v 0) (v 1) (left (v 2)),fun v ↦ seqAt (v 0) (v 1) (right (v 2))] (by
    intro j; fin_cases j; exact .of_delta0 (ht.subM (.const 1)); exact .of_delta0 hl; exact .of_delta0 hr)

structure Evaluation (F : M → M → M → M) where
  eval : M → M
  definable : FirstOrderFunction (fun v : Fin 1 → M ↦ eval (v 0))
  zero : eval 0 = 0
  numeral : ∀ a, eval (lit a) = a
  application : ∀ f s t, eval (app f s t) = F f (eval s) (eval t)

theorem exists_evaluation (hPA : ModelsFirstOrderPA M) (F : M → M → M → M)
    (hF : FirstOrderFunction (fun v : Fin 3 → M ↦ F (v 0) (v 1) (v 2))) : Nonempty (Evaluation F) := by
  have hI0 : ModelsISigma 0 M ∅ := hPA.isSigma0
  have before w s w' s' i (h : ∀ j < i, seqAt w s j = seqAt w' s' j) : advance F w s i = advance F w' s' i := by
    by_cases hz : i = 0
    · simp [advance,hz]
    by_cases ht : tag i = 0
    · simp [advance,ht]
    have pos := lt_of_le_of_ne zero_le (Ne.symm hz)
    simp only [advance, ite_eq_right hz, ite_eq_right ht, h _ (OracleProgram.left_lt hI0 pos), h _ (OracleProgram.right_lt hI0 pos)]
  obtain ⟨E,dE,eqn⟩ := course_of_values hPA (advance F) (advance_def hI0 hF) before
  refine ⟨⟨E,dE,?_,?_,?_⟩⟩
  · obtain ⟨w,s,_,h⟩ := eqn 0
    simpa [advance] using h
  · intro a
    obtain ⟨w,s,_,h⟩ := eqn (lit a)
    have hz : lit a ≠ 0 := (lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)).ne'
    rw [advance,ite_eq_right hz] at h
    simpa only [tag,data,lit,OracleProgram.subM_add_one_eq,mUnpair1_mPair hI0,
      mUnpair2_mPair hI0,ite_true] using h
  · intro f x y
    obtain ⟨w,s,agree,h⟩ := eqn (app f x y)
    have pos : 0 < app f x y := lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
    have fpos : 0 < f+1 := lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
    have projL : left (app f x y) = x := by
      simp [left,data,app,mUnpair2_mPair hI0,mUnpair1_mPair hI0]
    have projR : right (app f x y) = y := by
      simp [right,data,app,mUnpair2_mPair hI0]
    have hx : left (app f x y) < app f x y := OracleProgram.left_lt hI0 pos
    have hy : right (app f x y) < app f x y := OracleProgram.right_lt hI0 pos
    rw [projL] at hx
    rw [projR] at hy
    rw [advance,ite_eq_right pos.ne',projL,projR,←agree _ hx.le,←agree _ hy.le] at h
    simpa only [tag,app,OracleProgram.subM_add_one_eq,mUnpair1_mPair hI0,ite_eq_right fpos.ne'] using h

theorem finite_atomic_truth (hPA : ModelsFirstOrderPA M) {F : M → M → M → M}
    (E : Evaluation F) (R : M → M → M → Prop)
    (hR : FirstOrderDefinable (fun v : Fin 3 → M ↦ R (v 0) (v 1) (v 2))) (B : M) :
    ∃ A < exp2 B, ∀ p s t, atom p s t < B →
      (bitM A (atom p s t) = 1 ↔ R p (E.eval s) (E.eval t)) := by
  have hI0 : ModelsISigma 0 M ∅ := hPA.isSigma0
  let fst (v : Fin 1 → M) := mUnpair1 (v 0)
  let snd (v : Fin 1 → M) := mUnpair2 (v 0)
  let l (v : Fin 1 → M) := mUnpair1 (snd v)
  let r (v : Fin 1 → M) := mUnpair2 (snd v)
  have hsnd : Delta0Function snd := .unpairRight hI0 (.var 0)
  have hd : FirstOrderDefinable (fun v : Fin 1 → M ↦ R (fst v) (E.eval (l v)) (E.eval (r v))) :=
    hR.comp ![fst,fun v ↦ E.eval (l v),fun v ↦ E.eval (r v)] (by
      intro j; fin_cases j
      · exact .of_delta0 (.unpairLeft hI0 (.var 0))
      · exact E.definable.comp ![l] (by intro k; fin_cases k; exact .of_delta0 (.unpairLeft hI0 hsnd))
      · exact E.definable.comp ![r] (by intro k; fin_cases k; exact .of_delta0 (.unpairRight hI0 hsnd)))
  obtain ⟨A,hA,ok⟩ := CodedSkolemCover.mask_of_definable hd hPA B
  refine ⟨A,hA,fun p s t h ↦ ?_⟩
  simpa only [fst,snd,l,r,atom,Matrix.cons_val_zero,mUnpair1_mPair hI0,mUnpair2_mPair hI0] using ok _ h

end Pigeonhole_Principle.UniversalSequence.Ground
