module

public import Pigeonhole_Principle.OrdinaryBoundedMajorants
public import Pigeonhole_Principle.OrdinaryExponentialGraph

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open ExpArith OrdinaryRelative

universe u

noncomputable def ordinaryExponentAt {q k : ℕ} (X Y : L2Term q) : L2Formula q k :=
  (exponentialGraph.{u}.substVars ![X, Y]).mapParams Fin.elim0

theorem ordinaryExponentAt_isSigma0 {q k : ℕ} (X Y : L2Term q) :
    (ordinaryExponentAt.{u} (k := k) X Y).IsSigma0 :=
  (exponentialGraph_isSigma0.{u}.substVars ![X, Y]).mapParams Fin.elim0

theorem ordinaryExponentAt_isOrdinary {q k : ℕ} {X Y : L2Term q}
    (hX : TermIsOrdinary X) (hY : TermIsOrdinary Y) :
    FormulaIsOrdinary (ordinaryExponentAt.{u} (k := k) X Y) := by
  apply (exponentialGraph_isOrdinary.{u}.substVars ![X, Y] ?_).mapParams Fin.elim0
  intro i
  fin_cases i <;> assumption

theorem holds_ordinaryExponentAt {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {q k : ℕ} (X Y : L2Term q)
    (v : Fin q → M) (S : Fin k → Set M) :
    (ordinaryExponentAt.{u} X Y).Holds v S ↔ Y.eval v = exp2 (X.eval v) := by
  rw [ordinaryExponentAt, L2Formula.holds_mapParams, L2Formula.holds_substVars]
  have hS : (S ∘ (Fin.elim0 : Fin 0 → Fin k)) = emptySetAssignment M := setAssignment_eq_empty _
  have hv : (fun i : Fin 2 ↦ (![X, Y] i).eval v) = ![X.eval v, Y.eval v] := by
    funext i
    fin_cases i <;> rfl
  rw [hS, hv]
  exact exponentialGraph_iff hI _ _

noncomputable def boundedTermGraph {m : ℕ} : (t : L2Term m) →
    {q k : ℕ} → (Fin m → L2Term q) → L2Term q → L2Term q → L2Formula q k
  | .var i, _, _, V, _, Y => .eq Y (V i)
  | .zero, _, _, _, _, Y => .eq Y .zero
  | .one, _, _, _, _, Y => .eq Y .one
  | .add s t, q, _, V, B, Y =>
      .bdExLe B (.bdExLe B.lift
        (((boundedTermGraph s (fun i ↦ (V i).lift.lift) B.lift.lift
          (.var (Fin.last q).castSucc)).and
          (boundedTermGraph t (fun i ↦ (V i).lift.lift) B.lift.lift
            (.var (Fin.last (q + 1))))).and
          (.eq Y.lift.lift (.add (.var (Fin.last q).castSucc) (.var (Fin.last (q + 1)))))))
  | .mul s t, q, _, V, B, Y =>
      .bdExLe B (.bdExLe B.lift
        (((boundedTermGraph s (fun i ↦ (V i).lift.lift) B.lift.lift
          (.var (Fin.last q).castSucc)).and
          (boundedTermGraph t (fun i ↦ (V i).lift.lift) B.lift.lift
            (.var (Fin.last (q + 1))))).and
          (.eq Y.lift.lift (.mul (.var (Fin.last q).castSucc) (.var (Fin.last (q + 1)))))))
  | .exp2 t, q, _, V, B, Y =>
      .bdExLe B ((boundedTermGraph t (fun i ↦ (V i).lift) B.lift (.var (Fin.last q))).and
        (ordinaryExponentAt.{u} (.var (Fin.last q)) Y.lift))

theorem boundedTermGraph_isSigma0 {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (B Y : L2Term q) : (boundedTermGraph.{u} (k := k) t V B Y).IsSigma0 := by
  induction t generalizing q with
  | var i => exact .eq _ _
  | zero => exact .eq _ _
  | one => exact .eq _ _
  | add s t ihs iht | mul s t ihs iht =>
      exact (((ihs _ _ _).and (iht _ _ _)).and (.eq _ _)).bdExLe _ |>.bdExLe _
  | exp2 t ih => exact ((ih _ _ _).and (ordinaryExponentAt_isSigma0 _ _)).bdExLe _

theorem boundedTermGraph_isOrdinary {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (B Y : L2Term q)
    (hV : ∀ i, TermIsOrdinary (V i)) (hB : TermIsOrdinary B) (hY : TermIsOrdinary Y) :
    FormulaIsOrdinary (boundedTermGraph.{u} (k := k) t V B Y) := by
  induction t generalizing q with
  | var i => exact ⟨hY, hV i⟩
  | zero | one => exact ⟨hY, trivial⟩
  | add s t ihs iht | mul s t ihs iht =>
      apply FormulaIsOrdinary.bdExLe (ht := hB)
      apply FormulaIsOrdinary.bdExLe (ht := hB.lift)
      exact ((ihs _ _ (.var (Fin.last q).castSucc) (fun i ↦ (hV i).lift.lift) hB.lift.lift trivial).and
        (iht _ _ (.var (Fin.last (q + 1))) (fun i ↦ (hV i).lift.lift) hB.lift.lift trivial)).and
          ⟨hY.lift.lift, trivial, trivial⟩
  | exp2 t ih =>
      exact ((ih _ _ (.var (Fin.last q)) (fun i ↦ (hV i).lift) hB.lift trivial).and
        (ordinaryExponentAt_isOrdinary (X := .var (Fin.last q)) trivial hY.lift)).bdExLe hB

private theorem boundedTermGraph_correct {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (B Y : L2Term q) (v : Fin q → M) (S : Fin k → Set M) :
    ((boundedTermGraph.{u} t V B Y).Holds v S → Y.eval v = t.eval (fun i ↦ (V i).eval v)) ∧
    (TermValuesBelow t (fun i ↦ (V i).eval v) (B.eval v) →
      Y.eval v = t.eval (fun i ↦ (V i).eval v) → (boundedTermGraph.{u} t V B Y).Holds v S) := by
  induction t generalizing q with
  | var i => exact ⟨fun h ↦ h, fun _ h ↦ h⟩
  | zero => exact ⟨fun h ↦ h, fun _ h ↦ h⟩
  | one => exact ⟨fun h ↦ h, fun _ h ↦ h⟩
  | add s t ihs iht =>
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨a, _, h⟩
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨b, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨hsub, hout⟩
        rcases (L2Formula.holds_and _ _ _ _).mp hsub with ⟨hs, ht⟩
        have hs' := (ihs _ _ _ _).1 hs
        have ht' := (iht _ _ _ _).1 ht
        simp only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc] at hs' ht'
        change Y.lift.lift.eval (Fin.snoc (Fin.snoc v a) b) =
          (.add (.var (Fin.last q).castSucc) (.var (Fin.last (q + 1))) : L2Term (q + 2)).eval
            (Fin.snoc (Fin.snoc v a) b) at hout
        simpa only [L2Term.eval_lift, L2Term.eval_add, L2Term.eval_var,
          Fin.snoc_last, Fin.snoc_castSucc, hs', ht'] using hout
      · intro hbound hout
        let a := s.eval (fun i ↦ (V i).eval v)
        let b := t.eval (fun i ↦ (V i).eval v)
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨a, hbound.2.1.eval_lt.le, (L2Formula.holds_bdExLe _ _ _ _).mpr ?_⟩
        refine ⟨b, by simpa only [L2Term.eval_lift] using hbound.2.2.eval_lt.le, ?_⟩
        apply (L2Formula.holds_and _ _ _ _).mpr
        refine ⟨(L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
        · apply (ihs _ _ _ _).2
          · simpa only [L2Term.eval_lift] using hbound.2.1
          · simp only [L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last, L2Term.eval_lift, a]
        · apply (iht _ _ _ _).2
          · simpa only [L2Term.eval_lift] using hbound.2.2
          · simp only [L2Term.eval_var, Fin.snoc_last, L2Term.eval_lift, b]
        · simpa only [L2Formula.holds_eq, L2Term.eval_lift, L2Term.eval_add,
            L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc] using hout
  | mul s t ihs iht =>
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨a, _, h⟩
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨b, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨hsub, hout⟩
        rcases (L2Formula.holds_and _ _ _ _).mp hsub with ⟨hs, ht⟩
        have hs' := (ihs _ _ _ _).1 hs
        have ht' := (iht _ _ _ _).1 ht
        simp only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc] at hs' ht'
        change Y.lift.lift.eval (Fin.snoc (Fin.snoc v a) b) =
          (.mul (.var (Fin.last q).castSucc) (.var (Fin.last (q + 1))) : L2Term (q + 2)).eval
            (Fin.snoc (Fin.snoc v a) b) at hout
        simpa only [L2Term.eval_lift, L2Term.eval_mul, L2Term.eval_var,
          Fin.snoc_last, Fin.snoc_castSucc, hs', ht'] using hout
      · intro hbound hout
        let a := s.eval (fun i ↦ (V i).eval v)
        let b := t.eval (fun i ↦ (V i).eval v)
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨a, hbound.2.1.eval_lt.le, (L2Formula.holds_bdExLe _ _ _ _).mpr ?_⟩
        refine ⟨b, by simpa only [L2Term.eval_lift] using hbound.2.2.eval_lt.le, ?_⟩
        apply (L2Formula.holds_and _ _ _ _).mpr
        refine ⟨(L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
        · apply (ihs _ _ _ _).2
          · simpa only [L2Term.eval_lift] using hbound.2.1
          · simp only [L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last, L2Term.eval_lift, a]
        · apply (iht _ _ _ _).2
          · simpa only [L2Term.eval_lift] using hbound.2.2
          · simp only [L2Term.eval_var, Fin.snoc_last, L2Term.eval_lift, b]
        · simpa only [L2Formula.holds_eq, L2Term.eval_lift, L2Term.eval_mul,
            L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc] using hout
  | exp2 t ih =>
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨a, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨ht, hout⟩
        have ht' := (ih _ _ _ _).1 ht
        simp only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last] at ht'
        have he := (holds_ordinaryExponentAt hI _ _ _ S).mp hout
        simpa only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, ht', L2Term.eval_exp2] using he
      · intro hbound hout
        let a := t.eval (fun i ↦ (V i).eval v)
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨a, hbound.2.eval_lt.le, (L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · apply (ih _ _ _ _).2
          · simpa only [L2Term.eval_lift] using hbound.2
          · simp only [L2Term.eval_var, Fin.snoc_last, L2Term.eval_lift, a]
        · apply (holds_ordinaryExponentAt hI _ _ _ S).mpr
          simpa only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, L2Term.eval_exp2, a] using hout

theorem boundedTermGraph_sound {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (B Y : L2Term q) (v : Fin q → M) (S : Fin k → Set M)
    (h : (boundedTermGraph.{u} t V B Y).Holds v S) :
    Y.eval v = t.eval (fun i ↦ (V i).eval v) :=
  (boundedTermGraph_correct hI t V B Y v S).1 h

theorem boundedTermGraph_complete {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (B Y : L2Term q) (v : Fin q → M) (S : Fin k → Set M)
    (hb : TermValuesBelow t (fun i ↦ (V i).eval v) (B.eval v))
    (hy : Y.eval v = t.eval (fun i ↦ (V i).eval v)) :
    (boundedTermGraph.{u} t V B Y).Holds v S :=
  (boundedTermGraph_correct hI t V B Y v S).2 hb hy

theorem boundedTermGraph_iff {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (B Y : L2Term q) (v : Fin q → M) (S : Fin k → Set M)
    (hb : TermValuesBelow t (fun i ↦ (V i).eval v) (B.eval v)) :
    (boundedTermGraph.{u} t V B Y).Holds v S ↔ Y.eval v = t.eval (fun i ↦ (V i).eval v) :=
  ⟨boundedTermGraph_sound hI t V B Y v S, boundedTermGraph_complete hI t V B Y v S hb⟩

end Pigeonhole_Principle.OrdinaryArithmetic
