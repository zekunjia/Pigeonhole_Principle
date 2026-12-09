module

public import Pigeonhole_Principle.OrdinaryBoundedTermGraphs

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open ExpArith OrdinaryArithmetic

universe u

noncomputable def termGraph {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (Y : L2Term q) : L2Formula q k :=
  (boundedTermGraph.{u} t (fun i ↦ (V i).lift) (.var (Fin.last q)) Y.lift).ex

theorem termGraph_isOrdinary {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (Y : L2Term q)
    (hV : ∀ i, TermIsOrdinary (V i)) (hY : TermIsOrdinary Y) :
    FormulaIsOrdinary (termGraph.{u} (k := k) t V Y) :=
  (boundedTermGraph_isOrdinary t _ (.var (Fin.last q)) Y.lift
    (fun i ↦ (hV i).lift) trivial hY.lift).ex

theorem holds_termGraph {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m q k : ℕ} (t : L2Term m)
    (V : Fin m → L2Term q) (Y : L2Term q) (v : Fin q → M) (S : Fin k → Set M) :
    (termGraph.{u} t V Y).Holds v S ↔ Y.eval v = t.eval (fun i ↦ (V i).eval v) := by
  rw [termGraph, L2Formula.holds_ex]
  constructor
  · rintro ⟨B, h⟩
    have hh := boundedTermGraph_sound hI t (fun i ↦ (V i).lift)
      (.var (Fin.last q)) Y.lift (Fin.snoc v B) S h
    simpa only [L2Term.eval_lift] using hh
  · intro hy
    let B := (termMajorant t).eval (fun i ↦ (V i).eval v)
    refine ⟨B, boundedTermGraph_complete hI t _ _ _ _ S ?_ ?_⟩
    · simpa only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, B] using
        termValuesBelow_majorant t (fun i ↦ (V i).eval v)
    · simpa only [L2Term.eval_lift] using hy

noncomputable def ordinaryEquality {m k : ℕ} (s t : L2Term m) : L2Formula m k :=
  (((termGraph.{u} s (fun i ↦ .var i.castSucc.castSucc)
      (.var (Fin.last m).castSucc)).and
    ((termGraph.{u} t (fun i ↦ .var i.castSucc.castSucc)
      (.var (Fin.last (m + 1)))).and
      (.eq (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))))).ex).ex

noncomputable def ordinaryOrder {m k : ℕ} (s t : L2Term m) : L2Formula m k :=
  (((termGraph.{u} s (fun i ↦ .var i.castSucc.castSucc)
      (.var (Fin.last m).castSucc)).and
    ((termGraph.{u} t (fun i ↦ .var i.castSucc.castSucc)
      (.var (Fin.last (m + 1)))).and
      (.le (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))))).ex).ex

noncomputable def ordinaryMembership {m k : ℕ} (j : Fin k) (t : L2Term m) : L2Formula m k :=
  ((termGraph.{u} t (fun i ↦ .var i.castSucc) (.var (Fin.last m))).and
    (.mem j (.var (Fin.last m)))).ex

theorem ordinaryEquality_isOrdinary {m k : ℕ} (s t : L2Term m) :
    FormulaIsOrdinary (ordinaryEquality.{u} (k := k) s t) := by
  unfold ordinaryEquality
  apply FormulaIsOrdinary.ex
  apply FormulaIsOrdinary.ex
  apply FormulaIsOrdinary.and
  · exact termGraph_isOrdinary s (fun i ↦ .var i.castSucc.castSucc)
      (.var (Fin.last m).castSucc) (fun _ ↦ trivial) trivial
  · apply FormulaIsOrdinary.and
    · exact termGraph_isOrdinary t (fun i ↦ .var i.castSucc.castSucc)
        (.var (Fin.last (m + 1))) (fun _ ↦ trivial) trivial
    · exact ⟨trivial, trivial⟩

theorem ordinaryOrder_isOrdinary {m k : ℕ} (s t : L2Term m) :
    FormulaIsOrdinary (ordinaryOrder.{u} (k := k) s t) := by
  unfold ordinaryOrder
  apply FormulaIsOrdinary.ex
  apply FormulaIsOrdinary.ex
  apply FormulaIsOrdinary.and
  · exact termGraph_isOrdinary s (fun i ↦ .var i.castSucc.castSucc)
      (.var (Fin.last m).castSucc) (fun _ ↦ trivial) trivial
  · apply FormulaIsOrdinary.and
    · exact termGraph_isOrdinary t (fun i ↦ .var i.castSucc.castSucc)
        (.var (Fin.last (m + 1))) (fun _ ↦ trivial) trivial
    · exact ⟨trivial, trivial⟩

theorem ordinaryMembership_isOrdinary {m k : ℕ} (j : Fin k) (t : L2Term m) :
    FormulaIsOrdinary (ordinaryMembership.{u} j t) := by
  unfold ordinaryMembership
  apply FormulaIsOrdinary.ex
  apply FormulaIsOrdinary.and
  · exact termGraph_isOrdinary t (fun i ↦ .var i.castSucc) (.var (Fin.last m))
      (fun _ ↦ trivial) trivial
  · trivial

theorem holds_ordinaryEquality {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m k : ℕ} (s t : L2Term m)
    (v : Fin m → M) (S : Fin k → Set M) :
    (ordinaryEquality.{u} s t).Holds v S ↔ s.eval v = t.eval v := by
  simp only [ordinaryEquality, L2Formula.holds_ex, L2Formula.holds_and,
    holds_termGraph hI, L2Formula.holds_eq, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ha.symm.trans (hab.trans hb)
  · intro h
    exact ⟨s.eval v, t.eval v, rfl, rfl, h⟩

theorem holds_ordinaryOrder {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m k : ℕ} (s t : L2Term m)
    (v : Fin m → M) (S : Fin k → Set M) :
    (ordinaryOrder.{u} s t).Holds v S ↔ s.eval v ≤ t.eval v := by
  simp only [ordinaryOrder, L2Formula.holds_ex, L2Formula.holds_and,
    holds_termGraph hI, L2Formula.holds_le, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    simpa only [ha, hb] using hab
  · intro h
    exact ⟨s.eval v, t.eval v, rfl, rfl, h⟩

theorem holds_ordinaryMembership {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m k : ℕ} (j : Fin k) (t : L2Term m)
    (v : Fin m → M) (S : Fin k → Set M) :
    (ordinaryMembership.{u} j t).Holds v S ↔ t.eval v ∈ S j := by
  simp only [ordinaryMembership, L2Formula.holds_ex, L2Formula.holds_and,
    holds_termGraph hI, L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨a, ha, hmem⟩
    simpa only [ha] using hmem
  · intro h
    exact ⟨t.eval v, rfl, h⟩

noncomputable def ordinaryEquivalent : {m k : ℕ} → L2Formula m k → L2Formula m k
  | _, _, .falsum => .falsum
  | _, _, .eq s t => ordinaryEquality.{u} s t
  | _, _, .le s t => ordinaryOrder.{u} s t
  | _, _, .mem j t => ordinaryMembership.{u} j t
  | _, _, .imp φ ψ => .imp (ordinaryEquivalent φ) (ordinaryEquivalent ψ)
  | _, _, .all φ => .all (ordinaryEquivalent φ)

theorem ordinaryEquivalent_isOrdinary {m k : ℕ} (φ : L2Formula m k) :
    FormulaIsOrdinary (ordinaryEquivalent.{u} φ) := by
  induction φ with
  | falsum => trivial
  | eq s t => exact ordinaryEquality_isOrdinary s t
  | le s t => exact ordinaryOrder_isOrdinary s t
  | mem j t => exact ordinaryMembership_isOrdinary j t
  | imp φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | all φ ih => exact ih

theorem holds_ordinaryEquivalent {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) {m k : ℕ} (φ : L2Formula m k)
    (v : Fin m → M) (S : Fin k → Set M) :
    (ordinaryEquivalent.{u} φ).Holds v S ↔ φ.Holds v S := by
  induction φ with
  | falsum => rfl
  | eq s t => exact holds_ordinaryEquality hI s t v S
  | le s t => exact holds_ordinaryOrder hI s t v S
  | mem j t => exact holds_ordinaryMembership hI j t v S
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v S) (ihψ v S)
  | all φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x) S

theorem exists_ordinary_translation {m k : ℕ} (φ : L2Formula m k) :
    ∃ ψ : L2Formula m k, FormulaIsOrdinary ψ ∧
      ∀ {M : Type u} [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M)
        (v : Fin m → M) (S : Fin k → Set M), ψ.Holds v S ↔ φ.Holds v S :=
  ⟨ordinaryEquivalent.{u} φ, ordinaryEquivalent_isOrdinary φ,
    fun hI v S ↦ holds_ordinaryEquivalent hI φ v S⟩

end Pigeonhole_Principle.OrdinaryRelative
