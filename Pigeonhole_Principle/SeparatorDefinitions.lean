module

public import Pigeonhole_Principle.CertificateUniversalGraph

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith

variable {M : Type*} [ExpArith M]

def separatorRange (j : M) : M := exp2 j
def separatorDomain (j : M) : M := exp2 (2 * j + 1)

def Safe (φ : FOFormula 4) (z : M) : Prop :=
  ∀ j : M, ∀ u < separatorDomain j, ∀ u' < separatorDomain j,
    ∀ a < separatorRange j, ∀ a' < separatorRange j,
      FOHolds φ ![u, a, j, z] → FOHolds φ ![u', a', j, z] → (u = u' ↔ a = a')

def Tot (φ : FOFormula 4) (j z : M) : Prop :=
  ∀ u < separatorDomain j, ∃ a < separatorRange j, FOHolds φ ![u, a, j, z]

def CofTot (φ : FOFormula 4) (z : M) : Prop :=
  ∀ i : M, ∃ j : M, i ≤ j ∧ Tot φ j z

/-- No single parameter defines partial injections [0, 2^(2j+1)) → [0, 2^j) for all j that are
total for cofinally many j. -/
def Sep (φ : FOFormula 4) (M : Type*) [ExpArith M] : Prop :=
  ∀ z : M, ¬ (Safe φ z ∧ CofTot φ z)

def ModelsSeparators (M : Type*) [ExpArith M] : Prop :=
  ∀ φ : FOFormula 4, φ.IsSigma 2 → Sep φ M

namespace SeparatorSyntax

def domainTerm {r : ℕ} (j : L2Term r) : L2Term r :=
  .exp2 (.add (.mul (.add .one .one) j) .one)

def safeBody (φ : FOFormula 4) : FOFormula 6 :=
  .imp (.lt (.var 2) (domainTerm (.var 1)))
    (.imp (.lt (.var 3) (domainTerm (.var 1)))
      (.imp (.lt (.var 4) (.exp2 (.var 1)))
        (.imp (.lt (.var 5) (.exp2 (.var 1)))
          (.imp (φ.renameVars ![2, 4, 1, 0])
            (.imp (φ.renameVars ![3, 5, 1, 0])
              (.and (.imp (.eq (.var 2) (.var 3)) (.eq (.var 4) (.var 5)))
                (.imp (.eq (.var 4) (.var 5)) (.eq (.var 2) (.var 3)))))))))

def safeFormula (φ : FOFormula 4) : FOFormula 1 := (safeBody φ).all.all.all.all.all

def totalFormula (φ : FOFormula 4) : FOFormula 2 :=
  .all (.imp (.lt (.var 2) (domainTerm (.var 1)))
    (.ex (.and (.lt (.var 3) (.exp2 (.var 1))) (φ.renameVars ![2, 3, 1, 0]))))

def cofinalTotalFormula (φ : FOFormula 4) : FOFormula 1 :=
  .all (.ex (.and (.le (.var 1) (.var 2)) ((totalFormula φ).renameVars ![0, 2])))

def sentence (φ : FOFormula 4) : FOFormula 0 :=
  ((safeFormula φ).and (cofinalTotalFormula φ)).not.all

@[simp] theorem eval_domainTerm {r : ℕ} (v : Fin r → M) (j : L2Term r) :
    (domainTerm j).eval v = separatorDomain (j.eval v) := by
  simp [domainTerm, separatorDomain, one_add_one_eq_two]

theorem safeFormula_iff (φ : FOFormula 4) (z : M) :
    FOHolds (safeFormula φ) ![z] ↔ Safe φ z := by
  simp only [safeFormula, FOHolds, L2Formula.holds_all,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
  change (∀ j u u' a a' : M, FOHolds (safeBody φ) ![z, j, u, u', a, a']) ↔ _
  have hev (j u u' a a' : M) : FOHolds (safeBody φ) ![z, j, u, u', a, a'] ↔
      (u < separatorDomain j → u' < separatorDomain j → a < separatorRange j →
        a' < separatorRange j → FOHolds φ ![u, a, j, z] →
          FOHolds φ ![u', a', j, z] → (u = u' ↔ a = a')) := by
    have h1 : ![z, j, u, u', a, a'] ∘ ![(2 : Fin 6), 4, 1, 0] = ![u, a, j, z] := by
      ext i; fin_cases i <;> rfl
    have h2 : ![z, j, u, u', a, a'] ∘ ![(3 : Fin 6), 5, 1, 0] = ![u', a', j, z] := by
      ext i; fin_cases i <;> rfl
    simp [safeBody, FOHolds, L2Formula.holds_renameVars, h1, h2, separatorRange, iff_def]
  simp_rw [hev]
  constructor
  · intro h j u hu u' hu' a ha a' ha'
    exact h j u u' a a' hu hu' ha ha'
  · intro h j u u' a a' hu hu' ha ha'
    exact h j u hu u' hu' a ha a' ha'

theorem totalFormula_iff (φ : FOFormula 4) (z j : M) :
    FOHolds (totalFormula φ) ![z, j] ↔ Tot φ j z := by
  have he (u a : M) : ![z, j, u, a] ∘ ![(2 : Fin 4), 3, 1, 0] = ![u, a, j, z] := by
    ext i; fin_cases i <;> rfl
  simp [totalFormula, FOHolds, Tot, L2Formula.holds_renameVars, he, separatorRange]

theorem cofinalTotalFormula_iff (φ : FOFormula 4) (z : M) :
    FOHolds (cofinalTotalFormula φ) ![z] ↔ CofTot φ z := by
  have he (i j : M) : ![z, i, j] ∘ ![(0 : Fin 3), 2] = ![z, j] := by
    ext k; fin_cases k <;> rfl
  simp only [cofinalTotalFormula, FOHolds, L2Formula.holds_all, L2Formula.holds_ex,
    L2Formula.holds_and, L2Formula.holds_le, L2Term.eval_var, L2Formula.holds_renameVars,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
  change (∀ i : M, ∃ j : M, i ≤ j ∧ FOHolds (totalFormula φ) (![z, i, j] ∘ ![0, 2])) ↔ _
  simp_rw [he, totalFormula_iff]
  rfl

theorem sentence_iff (φ : FOFormula 4) :
    FOHolds (sentence φ) (Fin.elim0 : Fin 0 → M) ↔ Sep φ M := by
  have hvec (z : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) z = ![z] := by
    ext i; fin_cases i; rfl
  simp only [sentence, FOHolds, L2Formula.holds_all, L2Formula.holds_not, L2Formula.holds_and]
  simp only [hvec]
  change (∀ z : M, ¬ (FOHolds (safeFormula φ) ![z] ∧ FOHolds (cofinalTotalFormula φ) ![z])) ↔ _
  simp_rw [safeFormula_iff, cofinalTotalFormula_iff]
  rfl

end SeparatorSyntax

theorem safe_iff_of_graph_iff {φ ψ : FOFormula 4} {z z' : M}
    (h : ∀ u a j : M, FOHolds φ ![u, a, j, z] ↔ FOHolds ψ ![u, a, j, z']) :
    Safe φ z ↔ Safe ψ z' := by simp only [Safe, h]

theorem cofTot_iff_of_graph_iff {φ ψ : FOFormula 4} {z z' : M}
    (h : ∀ u a j : M, FOHolds φ ![u, a, j, z] ↔ FOHolds ψ ![u, a, j, z']) :
    CofTot φ z ↔ CofTot ψ z' := by simp only [CofTot, Tot, h]

end Pigeonhole_Principle.Randomness
