module

public import Pigeonhole_Principle.OrdinaryBoundedTermGraphs

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open OrdinaryArithmetic

universe u

def liftedTerms {m q : ℕ} (V : Fin m → L2Term q) : Fin m → L2Term (q + 1) :=
  fun i ↦ (V i).lift

def extendedTerms {m q : ℕ} (V : Fin m → L2Term q) : Fin (m + 1) → L2Term (q + 2) :=
  Fin.snoc (liftedTerms (liftedTerms V)) (.var (Fin.last (q + 1)))

theorem eval_extendedTerms {M : Type*} [ExpArith M] {m q : ℕ}
    (V : Fin m → L2Term q) (v : Fin q → M) (b x : M) :
    (fun i ↦ (extendedTerms V i).eval (Fin.snoc (Fin.snoc v b) x)) =
      Fin.snoc (fun i ↦ (V i).eval v) x := by
  funext i
  cases i using Fin.lastCases <;> simp [extendedTerms, liftedTerms]

theorem eval_liftedTerms {M : Type*} [ExpArith M] {m q : ℕ}
    (V : Fin m → L2Term q) (v : Fin q → M) (x : M) :
    (fun i ↦ (liftedTerms V i).eval (Fin.snoc v x)) = (fun i ↦ (V i).eval v) := by
  funext i
  simp only [liftedTerms, L2Term.eval_lift]

theorem ordinary_liftedTerms {m q : ℕ} {V : Fin m → L2Term q}
    (hV : ∀ i, TermIsOrdinary (V i)) : ∀ i, TermIsOrdinary (liftedTerms V i) :=
  fun i ↦ (hV i).lift

noncomputable def boundedFormulaMatrix : {m k q : ℕ} → BoundedSyntax m k →
    (Fin m → L2Term q) → L2Term q → L2Formula q k
  | _, _, _, .falsum, _, _ => .falsum
  | _, _, q, .eq t s, V, B =>
      let X : L2Term (q + 2) := .var (Fin.last q).castSucc
      let Y : L2Term (q + 2) := .var (Fin.last (q + 1))
      .bdExLe B (.bdExLe B.lift
        (((boundedTermGraph.{u} t (liftedTerms (liftedTerms V)) B.lift.lift X).and
          (boundedTermGraph.{u} s (liftedTerms (liftedTerms V)) B.lift.lift Y)).and (.eq X Y)))
  | _, _, q, .le t s, V, B =>
      let X : L2Term (q + 2) := .var (Fin.last q).castSucc
      let Y : L2Term (q + 2) := .var (Fin.last (q + 1))
      .bdExLe B (.bdExLe B.lift
        (((boundedTermGraph.{u} t (liftedTerms (liftedTerms V)) B.lift.lift X).and
          (boundedTermGraph.{u} s (liftedTerms (liftedTerms V)) B.lift.lift Y)).and (.le X Y)))
  | _, _, q, .mem j t, V, B =>
      .bdExLe B ((boundedTermGraph.{u} t (liftedTerms V) B.lift (.var (Fin.last q))).and
        (.mem j (.var (Fin.last q))))
  | _, _, _, .imp φ ψ, V, B => .imp (boundedFormulaMatrix φ V B) (boundedFormulaMatrix ψ V B)
  | _, _, q, .bdAllLe t φ, V, B =>
      .bdExLe B ((boundedTermGraph.{u} t (liftedTerms V) B.lift (.var (Fin.last q))).and
        (.bdAllLe (.var (Fin.last q))
          (boundedFormulaMatrix φ (extendedTerms V) B.lift.lift)))
  | _, _, q, .bdExLe t φ, V, B =>
      .bdExLe B ((boundedTermGraph.{u} t (liftedTerms V) B.lift (.var (Fin.last q))).and
        (.bdExLe (.var (Fin.last q))
          (boundedFormulaMatrix φ (extendedTerms V) B.lift.lift)))

theorem boundedFormulaMatrix_isSigma0 {m k q : ℕ} (φ : BoundedSyntax m k)
    (V : Fin m → L2Term q) (B : L2Term q) : (boundedFormulaMatrix.{u} φ V B).IsSigma0 := by
  induction φ generalizing q with
  | falsum => exact .falsum
  | eq t s => exact .bdExLe _ (.bdExLe _
      (((boundedTermGraph_isSigma0 _ _ _ _).and (boundedTermGraph_isSigma0 _ _ _ _)).and (.eq _ _)))
  | le t s => exact .bdExLe _ (.bdExLe _
      (((boundedTermGraph_isSigma0 _ _ _ _).and (boundedTermGraph_isSigma0 _ _ _ _)).and (.le _ _)))
  | mem j t => exact .bdExLe _ ((boundedTermGraph_isSigma0 _ _ _ _).and (.mem _ _))
  | imp φ ψ ihφ ihψ => exact .imp (ihφ V B) (ihψ V B)
  | bdAllLe t φ ih => exact .bdExLe _ ((boundedTermGraph_isSigma0 _ _ _ _).and
      (.bdAllLe _ (ih _ _)))
  | bdExLe t φ ih => exact .bdExLe _ ((boundedTermGraph_isSigma0 _ _ _ _).and
      (.bdExLe _ (ih _ _)))

theorem boundedFormulaMatrix_isOrdinary {m k q : ℕ} (φ : BoundedSyntax m k)
    (V : Fin m → L2Term q) (B : L2Term q)
    (hV : ∀ i, TermIsOrdinary (V i)) (hB : TermIsOrdinary B) :
    FormulaIsOrdinary (boundedFormulaMatrix.{u} φ V B) := by
  induction φ generalizing q with
  | falsum => trivial
  | eq t s =>
      apply FormulaIsOrdinary.bdExLe (ht := hB)
      apply FormulaIsOrdinary.bdExLe (ht := hB.lift)
      exact ((boundedTermGraph_isOrdinary t _ _ (.var (Fin.last q).castSucc)
        (ordinary_liftedTerms (ordinary_liftedTerms hV)) hB.lift.lift trivial).and
        (boundedTermGraph_isOrdinary s _ _ (.var (Fin.last (q + 1)))
          (ordinary_liftedTerms (ordinary_liftedTerms hV)) hB.lift.lift trivial)).and
        ⟨trivial, trivial⟩
  | le t s =>
      apply FormulaIsOrdinary.bdExLe (ht := hB)
      apply FormulaIsOrdinary.bdExLe (ht := hB.lift)
      exact ((boundedTermGraph_isOrdinary t _ _ (.var (Fin.last q).castSucc)
        (ordinary_liftedTerms (ordinary_liftedTerms hV)) hB.lift.lift trivial).and
        (boundedTermGraph_isOrdinary s _ _ (.var (Fin.last (q + 1)))
          (ordinary_liftedTerms (ordinary_liftedTerms hV)) hB.lift.lift trivial)).and
        ⟨trivial, trivial⟩
  | mem j t =>
      apply FormulaIsOrdinary.bdExLe (ht := hB)
      exact (boundedTermGraph_isOrdinary t _ _ (.var (Fin.last q)) (ordinary_liftedTerms hV) hB.lift trivial).and
        trivial
  | imp φ ψ ihφ ihψ => exact ⟨ihφ V B hV hB, ihψ V B hV hB⟩
  | bdAllLe t φ ih =>
      apply FormulaIsOrdinary.bdExLe (ht := hB)
      refine (boundedTermGraph_isOrdinary t _ _ (.var (Fin.last q)) (ordinary_liftedTerms hV) hB.lift trivial).and ?_
      apply FormulaIsOrdinary.bdAllLe (ht := (show TermIsOrdinary (.var (Fin.last q)) from trivial))
      apply ih _ _ ?_ hB.lift.lift
      intro i
      cases i using Fin.lastCases <;> simp only [extendedTerms, Fin.snoc_last, Fin.snoc_castSucc]
      · trivial
      · exact (hV _).lift.lift
  | bdExLe t φ ih =>
      apply FormulaIsOrdinary.bdExLe (ht := hB)
      refine (boundedTermGraph_isOrdinary t _ _ (.var (Fin.last q)) (ordinary_liftedTerms hV) hB.lift trivial).and ?_
      apply FormulaIsOrdinary.bdExLe (ht := (show TermIsOrdinary (.var (Fin.last q)) from trivial))
      apply ih _ _ ?_ hB.lift.lift
      intro i
      cases i using Fin.lastCases <;> simp only [extendedTerms, Fin.snoc_last, Fin.snoc_castSucc]
      · trivial
      · exact (hV _).lift.lift

theorem boundedFormulaMatrix_iff {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m k q : ℕ} (φ : BoundedSyntax m k)
    (V : Fin m → L2Term q) (B : L2Term q) (v : Fin q → M) (S : Fin k → Set M)
    (hb : φ.Within (fun i ↦ (V i).eval v) (B.eval v)) :
    (boundedFormulaMatrix.{u} φ V B).Holds v S ↔ φ.formula.Holds (fun i ↦ (V i).eval v) S := by
  induction φ generalizing q with
  | falsum => rfl
  | eq t s =>
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨a, _, h⟩
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨b, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨hts, heq⟩
        rcases (L2Formula.holds_and _ _ _ _).mp hts with ⟨ht, hs⟩
        have ht' := boundedTermGraph_sound hI t _ _ _ _ S ht
        have hs' := boundedTermGraph_sound hI s _ _ _ _ S hs
        simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var,
          Fin.snoc_last, Fin.snoc_castSucc] at ht' hs'
        simp only [L2Formula.holds_eq, L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last] at heq
        simpa only [BoundedSyntax.formula, L2Formula.holds_eq, ht', hs'] using heq
      · intro h
        let a := t.eval (fun i ↦ (V i).eval v)
        let b := s.eval (fun i ↦ (V i).eval v)
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨a, hb.1.eval_lt.le, (L2Formula.holds_bdExLe _ _ _ _).mpr ?_⟩
        refine ⟨b, by simpa only [L2Term.eval_lift] using hb.2.eval_lt.le, ?_⟩
        apply (L2Formula.holds_and _ _ _ _).mpr
        refine ⟨(L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
        · apply boundedTermGraph_complete hI t _ _ _ _ S
          · simpa only [liftedTerms, L2Term.eval_lift] using hb.1
          · simp only [L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last,
              liftedTerms, L2Term.eval_lift, a]
        · apply boundedTermGraph_complete hI s _ _ _ _ S
          · simpa only [liftedTerms, L2Term.eval_lift] using hb.2
          · simp only [L2Term.eval_var, Fin.snoc_last, liftedTerms, L2Term.eval_lift, b]
        · simpa only [BoundedSyntax.formula, L2Formula.holds_eq, L2Formula.holds_le,
            L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, a, b] using h
  | le t s =>
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨a, _, h⟩
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨b, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨hts, heq⟩
        rcases (L2Formula.holds_and _ _ _ _).mp hts with ⟨ht, hs⟩
        have ht' := boundedTermGraph_sound hI t _ _ _ _ S ht
        have hs' := boundedTermGraph_sound hI s _ _ _ _ S hs
        simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var,
          Fin.snoc_last, Fin.snoc_castSucc] at ht' hs'
        simp only [L2Formula.holds_le, L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last] at heq
        simpa only [BoundedSyntax.formula, L2Formula.holds_le, ht', hs'] using heq
      · intro h
        let a := t.eval (fun i ↦ (V i).eval v)
        let b := s.eval (fun i ↦ (V i).eval v)
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨a, hb.1.eval_lt.le, (L2Formula.holds_bdExLe _ _ _ _).mpr ?_⟩
        refine ⟨b, by simpa only [L2Term.eval_lift] using hb.2.eval_lt.le, ?_⟩
        apply (L2Formula.holds_and _ _ _ _).mpr
        refine ⟨(L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
        · apply boundedTermGraph_complete hI t _ _ _ _ S
          · simpa only [liftedTerms, L2Term.eval_lift] using hb.1
          · simp only [L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last,
              liftedTerms, L2Term.eval_lift, a]
        · apply boundedTermGraph_complete hI s _ _ _ _ S
          · simpa only [liftedTerms, L2Term.eval_lift] using hb.2
          · simp only [L2Term.eval_var, Fin.snoc_last, liftedTerms, L2Term.eval_lift, b]
        · simpa only [BoundedSyntax.formula, L2Formula.holds_eq, L2Formula.holds_le,
            L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, a, b] using h
  | mem j t =>
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨a, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨ht, hmem⟩
        have ht' := boundedTermGraph_sound hI t _ _ _ _ S ht
        simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last] at ht'
        simp only [L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last] at hmem
        simpa only [BoundedSyntax.formula, L2Formula.holds_mem, ht'] using hmem
      · intro h
        let a := t.eval (fun i ↦ (V i).eval v)
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨a, hb.eval_lt.le, (L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · apply boundedTermGraph_complete hI t _ _ _ _ S
          · simpa only [BoundedSyntax.Within, liftedTerms, L2Term.eval_lift] using hb
          · simp only [L2Term.eval_var, Fin.snoc_last, liftedTerms, L2Term.eval_lift, a]
        · simpa only [BoundedSyntax.formula, L2Formula.holds_mem, L2Term.eval_var,
            Fin.snoc_last, a] using h
  | imp φ ψ ihφ ihψ =>
      exact imp_congr (ihφ V B v S hb.1) (ihψ V B v S hb.2)
  | bdAllLe t φ ih =>
      have hbody (x : M) (hx : x ≤ t.eval (fun i ↦ (V i).eval v)) :
          (boundedFormulaMatrix.{u} φ (extendedTerms V) B.lift.lift).Holds
            (Fin.snoc (Fin.snoc v (t.eval (fun i ↦ (V i).eval v))) x) S ↔
          φ.formula.Holds (Fin.snoc (fun i ↦ (V i).eval v) x) S := by
        have hh := ih (extendedTerms V) B.lift.lift
          (Fin.snoc (Fin.snoc v (t.eval (fun i ↦ (V i).eval v))) x) S
          (by simpa only [eval_extendedTerms, L2Term.eval_lift] using hb.2 x hx)
        simpa only [eval_extendedTerms] using hh
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨b, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨ht, hall⟩
        have ht' := boundedTermGraph_sound hI t _ _ _ _ S ht
        simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last] at ht'
        subst b
        apply (L2Formula.holds_bdAllLe _ _ _ _).mpr
        intro x hx
        exact (hbody x hx).mp ((L2Formula.holds_bdAllLe _ _ _ _).mp hall x
          (by simpa only [L2Term.eval_var, Fin.snoc_last] using hx))
      · intro h
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨t.eval (fun i ↦ (V i).eval v), hb.1.eval_lt.le,
          (L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · apply boundedTermGraph_complete hI t _ _ _ _ S
          · simpa only [liftedTerms, L2Term.eval_lift] using hb.1
          · simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
        · apply (L2Formula.holds_bdAllLe _ _ _ _).mpr
          intro x hx
          have hx : x ≤ t.eval (fun i ↦ (V i).eval v) := by
            simpa only [L2Term.eval_var, Fin.snoc_last] using hx
          exact (hbody x hx).mpr ((L2Formula.holds_bdAllLe _ _ _ _).mp h x hx)
  | bdExLe t φ ih =>
      have hbody (x : M) (hx : x ≤ t.eval (fun i ↦ (V i).eval v)) :
          (boundedFormulaMatrix.{u} φ (extendedTerms V) B.lift.lift).Holds
            (Fin.snoc (Fin.snoc v (t.eval (fun i ↦ (V i).eval v))) x) S ↔
          φ.formula.Holds (Fin.snoc (fun i ↦ (V i).eval v) x) S := by
        have hh := ih (extendedTerms V) B.lift.lift
          (Fin.snoc (Fin.snoc v (t.eval (fun i ↦ (V i).eval v))) x) S
          (by simpa only [eval_extendedTerms, L2Term.eval_lift] using hb.2 x hx)
        simpa only [eval_extendedTerms] using hh
      constructor
      · intro h
        rcases (L2Formula.holds_bdExLe _ _ _ _).mp h with ⟨b, _, h⟩
        rcases (L2Formula.holds_and _ _ _ _).mp h with ⟨ht, hex⟩
        have ht' := boundedTermGraph_sound hI t _ _ _ _ S ht
        simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last] at ht'
        subst b
        obtain ⟨x, hx, hh⟩ := (L2Formula.holds_bdExLe _ _ _ _).mp hex
        have hx' : x ≤ t.eval (fun i ↦ (V i).eval v) := by
          simpa only [L2Term.eval_var, Fin.snoc_last] using hx
        exact (L2Formula.holds_bdExLe _ _ _ _).mpr ⟨x, hx', (hbody x hx').mp hh⟩
      · intro h
        obtain ⟨x, hx, hh⟩ := (L2Formula.holds_bdExLe _ _ _ _).mp h
        apply (L2Formula.holds_bdExLe _ _ _ _).mpr
        refine ⟨t.eval (fun i ↦ (V i).eval v), hb.1.eval_lt.le,
          (L2Formula.holds_and _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · apply boundedTermGraph_complete hI t _ _ _ _ S
          · simpa only [liftedTerms, L2Term.eval_lift] using hb.1
          · simp only [liftedTerms, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
        · exact (L2Formula.holds_bdExLe _ _ _ _).mpr
            ⟨x, by simpa only [L2Term.eval_var, Fin.snoc_last] using hx, (hbody x hx).mpr hh⟩

end Pigeonhole_Principle.OrdinaryRelative
