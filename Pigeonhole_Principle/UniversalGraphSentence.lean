module

public import Pigeonhole_Principle.CertificateUniversalGraph

@[expose] public section

namespace Pigeonhole_Principle.Randomness

universe u

namespace GammaSyntax

def totalFormula (θ : FOFormula 3) : FOFormula 3 :=
  .all (.imp (.lt (.var 3) (.var 1))
    (.ex (.and (.lt (.var 4) (.var 0)) (θ.renameVars ![2, 3, 4]))))

def injectionBody (θ : FOFormula 3) : FOFormula 7 :=
  .imp (.lt (.var 3) (.var 1))
    (.imp (.lt (.var 4) (.var 1))
      (.imp (.lt (.var 5) (.var 0))
        (.imp (.lt (.var 6) (.var 0))
          (.imp (θ.renameVars ![2, 3, 5])
            (.imp (θ.renameVars ![2, 4, 6])
              (.iff (.eq (.var 3) (.var 4)) (.eq (.var 5) (.var 6))))))))

def injectionFormula (θ : FOFormula 3) : FOFormula 3 :=
  (totalFormula θ).and (injectionBody θ).all.all.all.all

def sentence (θ : FOFormula 3) : FOFormula 0 :=
  (injectionFormula θ).not.all.ex.all

variable {M : Type*} [ExpArith M]

theorem totalFormula_iff (θ : FOFormula 3) (c y p : M) :
    FOHolds (totalFormula θ) ![c, y, p] ↔
      ∀ x < y, ∃ a < c, FOHolds θ ![p, x, a] := by
  have hv (x a : M) : ![c, y, p, x, a] ∘ ![(2 : Fin 5), 3, 4] = ![p, x, a] := by
    funext j
    fin_cases j <;> rfl
  simp [totalFormula, FOHolds, L2Formula.holds_renameVars, hv]

theorem injectionFormula_iff (θ : FOFormula 3) (c y p : M) :
    FOHolds (injectionFormula θ) ![c, y, p] ↔ FormulaInjection θ ![p] y c := by
  have hv (x a : M) : Fin.snoc (Fin.snoc ![p] x) a = ![p, x, a] := by
    funext j
    fin_cases j <;> rfl
  have hb (x x' a a' : M) : FOHolds (injectionBody θ) ![c, y, p, x, x', a, a'] ↔
      (x < y → x' < y → a < c → a' < c → FOHolds θ ![p, x, a] →
        FOHolds θ ![p, x', a'] → (x = x' ↔ a = a')) := by
    have h1 : ![c, y, p, x, x', a, a'] ∘ ![(2 : Fin 7), 3, 5] = ![p, x, a] := by
      funext j
      fin_cases j <;> rfl
    have h2 : ![c, y, p, x, x', a, a'] ∘ ![(2 : Fin 7), 4, 6] = ![p, x', a'] := by
      funext j
      fin_cases j <;> rfl
    simp [injectionBody, FOHolds, L2Formula.holds_renameVars, h1, h2]
  simp only [injectionFormula, FOHolds, L2Formula.holds_and, L2Formula.holds_all,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
  change (FOHolds (totalFormula θ) ![c, y, p] ∧
    ∀ x x' a a' : M, FOHolds (injectionBody θ) ![c, y, p, x, x', a, a']) ↔ _
  rw [totalFormula_iff]
  simp_rw [hb]
  simp only [FormulaInjection, hv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx x' hx' a ha a' ha'
    exact h x x' a a' hx hx' ha ha'
  · intro h x x' a a' hx hx' ha ha'
    exact h x hx x' hx' a ha a' ha'

theorem sentence_iff (θ : FOFormula 3) :
    FOHolds (sentence θ) (Fin.elim0 : Fin 0 → M) ↔
      ∀ c : M, ∃ y : M, ∀ p : M, ¬ FormulaInjection θ ![p] y c := by
  have hv (c : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) c = ![c] := by
    funext j
    fin_cases j
    rfl
  simp only [sentence, FOHolds, L2Formula.holds_all, L2Formula.holds_ex,
    L2Formula.holds_not, hv, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
  change (∀ c : M, ∃ y : M, ∀ p : M, ¬ FOHolds (injectionFormula θ) ![c, y, p]) ↔ _
  simp_rw [injectionFormula_iff]

end GammaSyntax

noncomputable def gammaSentence : FOFormula 0 := GammaSyntax.sentence universalGraphFormula.{u}

theorem gammaSentence_iff {M : Type u} [ExpArith M] :
    FOHolds gammaSentence.{u} (Fin.elim0 : Fin 0 → M) ↔ Gamma M :=
  GammaSyntax.sentence_iff universalGraphFormula

theorem gammaSentence_iff_gphp {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) :
    FOHolds gammaSentence.{u} (Fin.elim0 : Fin 0 → M) ↔ ModelsGPHP 2 M :=
  gammaSentence_iff.trans (gamma_iff_gphp hI)

end Pigeonhole_Principle.Randomness
