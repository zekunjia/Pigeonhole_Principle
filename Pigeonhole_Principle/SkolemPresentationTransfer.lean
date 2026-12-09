module

public import Pigeonhole_Principle.SkolemFormulas
public import Pigeonhole_Principle.FirstOrderElementary

@[expose] public section

namespace Pigeonhole_Principle

namespace SkolemPresentation

def functionalSentence (G : FOFormula 3) : FOFormula 0 :=
  ((G.renameVars ![0, 1, 2]).imp
    ((G.renameVars ![0, 1, 3]).imp (.eq (.var 2) (.var 3)))).all.all.all.all

theorem functionalSentence_iff {M : Type*} [ExpArith M] (G : FOFormula 3) :
    FOHolds (functionalSentence G) (Fin.elim0 : Fin 0 → M) ↔
      ∀ a e x y : M, FOHolds G ![a, e, x] → FOHolds G ![a, e, y] → x = y := by
  have hsingle (a : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) a = ![a] := by
    ext i
    fin_cases i
    rfl
  have hleft (a e x y : M) : ![a, e, x, y] ∘ ![0, 1, 2] = ![a, e, x] := by
    ext i
    fin_cases i <;> rfl
  have hright (a e x y : M) : ![a, e, x, y] ∘ ![0, 1, 3] = ![a, e, y] := by
    ext i
    fin_cases i <;> rfl
  simp [functionalSentence, FOHolds, hsingle, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, hleft, hright]

def witnessSentence (G χ : FOFormula 3) (e : ℕ) : FOFormula 0 :=
  (χ.ex.ex.imp
    ((G.substVars ![.var 0, .natLit e, .var 1]).and χ.ex).ex).all

theorem witnessSentence_iff {M : Type*} [ExpArith M]
    (G χ : FOFormula 3) (e : ℕ) :
    FOHolds (witnessSentence G χ e) (Fin.elim0 : Fin 0 → M) ↔
      ∀ a : M, (∃ y z : M, FOHolds χ ![a, y, z]) →
        ∃ y : M, FOHolds G ![a, (e : M), y] ∧ ∃ z : M, FOHolds χ ![a, y, z] := by
  have hsingle (a : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) a = ![a] := by
    ext i
    fin_cases i
    rfl
  have hvals (a y : M) :
      (fun i ↦ (![L2Term.var 0, .natLit e, .var 1] i).eval ![a, y]) =
        ![a, (e : M), y] := by
    ext i
    fin_cases i <;> simp
  simp [witnessSentence, FOHolds, hsingle, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, hvals]

def of_elementary_nat {n : ℕ} (S : SkolemPresentation n ℕ)
    {N : Type} [ExpArith N] {e : ℕ → N} (he : IsFirstOrderElementary e) :
    SkolemPresentation n N where
  graph := S.graph
  graph_sigma := S.graph_sigma
  functional := by
    have hsource := (functionalSentence_iff S.graph).mpr S.functional
    have htarget := (he (functionalSentence S.graph) Fin.elim0).mp hsource
    have henv : e ∘ (Fin.elim0 : Fin 0 → ℕ) = (Fin.elim0 : Fin 0 → N) := by
      ext i
      exact i.elim0
    rw [henv] at htarget
    exact (functionalSentence_iff S.graph).mp htarget
  standard_witness := by
    intro χ hχ
    obtain ⟨k, hk⟩ := S.standard_witness χ hχ
    have hsource := (witnessSentence_iff S.graph χ k).mpr hk
    have htarget := (he (witnessSentence S.graph χ k) Fin.elim0).mp hsource
    have henv : e ∘ (Fin.elim0 : Fin 0 → ℕ) = (Fin.elim0 : Fin 0 → N) := by
      ext i
      exact i.elim0
    rw [henv] at htarget
    exact ⟨k, (witnessSentence_iff S.graph χ k).mp htarget⟩

end SkolemPresentation

theorem exists_skolemPresentation_of_elementary_nat {n : ℕ}
    (U : UniversalPiFormula n) {N : Type} [ExpArith N]
    {e : ℕ → N} (he : IsFirstOrderElementary e) :
    Nonempty (SkolemPresentation n N) :=
  ⟨U.skolemPresentationNat.of_elementary_nat he⟩

end Pigeonhole_Principle
