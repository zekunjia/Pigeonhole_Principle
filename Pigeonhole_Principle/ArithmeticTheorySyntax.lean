module

public import Pigeonhole_Principle.FirstOrderSentenceSyntax
public import Pigeonhole_Principle.ElementaryExtensionTheory

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

inductive ArithmeticAxiom
  | zeroNeOne | addZero | addComm | addAssoc
  | mulZero | mulOne | mulComm | mulAssoc | distrib
  | leRefl | leTrans | leAntisymm | leTotal | zeroLe
  | addLe | addLt | mulLt | addWitness | successor
  | expZero | expSucc | expAdd | expMono | expGrowth

def arithmeticAxiomSentence : ArithmeticAxiom → FOFormula 0
  | .zeroNeOne => L2Formula.not (.eq .zero .one)
  | .addZero => allVariables (m := 1) (.eq (.add (.var 0) .zero) (.var 0))
  | .addComm => allVariables (m := 2) (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)))
  | .addAssoc => allVariables (m := 3)
      (.eq (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2))))
  | .mulZero => allVariables (m := 1) (.eq (.mul (.var 0) .zero) .zero)
  | .mulOne => allVariables (m := 1) (.eq (.mul (.var 0) .one) (.var 0))
  | .mulComm => allVariables (m := 2) (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
  | .mulAssoc => allVariables (m := 3)
      (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))))
  | .distrib => allVariables (m := 3)
      (.eq (.mul (.var 0) (.add (.var 1) (.var 2)))
        (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
  | .leRefl => allVariables (m := 1) (.le (.var 0) (.var 0))
  | .leTrans => allVariables (m := 3)
      (.imp (.le (.var 0) (.var 1)) (.imp (.le (.var 1) (.var 2)) (.le (.var 0) (.var 2))))
  | .leAntisymm => allVariables (m := 2)
      (.imp (.le (.var 0) (.var 1)) (.imp (.le (.var 1) (.var 0)) (.eq (.var 0) (.var 1))))
  | .leTotal => allVariables (m := 2) ((L2Formula.le (.var 0) (.var 1)).or (.le (.var 1) (.var 0)))
  | .zeroLe => allVariables (m := 1) (.le .zero (.var 0))
  | .addLe => allVariables (m := 3)
      (.imp (.le (.var 0) (.var 1)) (.le (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))))
  | .addLt => allVariables (m := 3)
      (.imp (.lt (.var 0) (.var 1)) (.lt (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))))
  | .mulLt => allVariables (m := 3)
      (.imp (.lt .zero (.var 2)) (.imp (.lt (.var 0) (.var 1))
        (.lt (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))))
  | .addWitness => allVariables (m := 2)
      ((L2Formula.le (.var 0) (.var 1)).iff
        (L2Formula.ex (.eq (.add (.var 0) (.var 2)) (.var 1))))
  | .successor => allVariables (m := 2)
      ((L2Formula.le (.add (.var 0) .one) (.var 1)).iff (.lt (.var 0) (.var 1)))
  | .expZero => .eq (.exp2 .zero) .one
  | .expSucc => allVariables (m := 1)
      (.eq (.exp2 (.add (.var 0) .one)) (.add (.exp2 (.var 0)) (.exp2 (.var 0))))
  | .expAdd => allVariables (m := 2)
      (.eq (.exp2 (.add (.var 0) (.var 1))) (.mul (.exp2 (.var 0)) (.exp2 (.var 1))))
  | .expMono => allVariables (m := 2)
      (.imp (.le (.var 0) (.var 1)) (.le (.exp2 (.var 0)) (.exp2 (.var 1))))
  | .expGrowth => allVariables (m := 1) (.lt (.var 0) (.exp2 (.var 0)))

def ExpArithmeticTheory : Theory := Set.range arithmeticAxiomSentence

theorem modelsExpArithmeticTheory (M : Type*) [ExpArith M] :
    ModelsTheory ExpArithmeticTheory M := by
  rintro φ ⟨a, rfl⟩
  cases a with
  | zeroNeOne => exact zero_ne_one
  | expZero => exact ExpArith.exp2_zero
  | addZero =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact add_zero (v 0)
  | addComm =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact add_comm (v 0) (v 1)
  | addAssoc =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact add_assoc (v 0) (v 1) (v 2)
  | mulZero =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact mul_zero (v 0)
  | mulOne =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact mul_one (v 0)
  | mulComm =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact mul_comm (v 0) (v 1)
  | mulAssoc =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact mul_assoc (v 0) (v 1) (v 2)
  | distrib =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact mul_add (v 0) (v 1) (v 2)
  | leRefl =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact le_rfl
  | leTrans =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact fun h h' ↦ le_trans h h'
  | leAntisymm =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact fun h h' ↦ le_antisymm h h'
  | leTotal =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact (L2Formula.holds_or _ _ _ _).mpr (le_total (v 0) (v 1))
  | zeroLe =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact zero_le
  | addLe =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact fun h ↦ add_le_add_left h (v 2)
  | addLt =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      simp only [FOHolds, L2Formula.holds_imp, L2Formula.holds_lt, L2Term.eval_var,
        L2Term.eval_add]
      exact fun h ↦ add_lt_add_left h (v 2)
  | mulLt =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      simp only [FOHolds, L2Formula.holds_imp, L2Formula.holds_lt, L2Term.eval_var,
        L2Term.eval_mul, L2Term.eval_zero]
      exact fun hz h ↦ mul_lt_mul_of_pos_left h hz
  | addWitness =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      simp only [FOHolds, L2Formula.holds_iff, L2Formula.holds_le, L2Formula.holds_ex,
        L2Formula.holds_eq, L2Term.eval_var, L2Term.eval_add]
      change v 0 ≤ v 1 ↔ ∃ x, v 0 + x = v 1
      exact ⟨fun h ↦ by obtain ⟨x, hx⟩ := exists_add_of_le h; exact ⟨x, hx.symm⟩,
        fun ⟨x, hx⟩ ↦ hx ▸ le_self_add⟩
  | successor =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      simp only [FOHolds, L2Formula.holds_iff, L2Formula.holds_le, L2Formula.holds_lt,
        L2Term.eval_add, L2Term.eval_var, L2Term.eval_one]
      exact ExpArith.add_one_le_iff
  | expSucc =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact ExpArith.exp2_succ (v 0)
  | expAdd =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact ExpArith.exp2_add (v 0) (v 1)
  | expMono =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact fun h ↦ ExpArith.exp2_mono h
  | expGrowth =>
      rw [arithmeticAxiomSentence, holds_allVariables]
      intro v
      exact (L2Formula.holds_lt _ _ _ _).mpr (ExpArith.lt_exp2 (v 0))

def InductionTheory (n : ℕ) : Theory :=
  {ψ | ∃ (m : ℕ) (φ : FOFormula (m + 1)), φ.IsSigma n ∧ ψ = allVariables (inductionInstance φ)}

theorem modelsInductionTheory_iff (n : ℕ) (M : Type*) [ExpArith M] :
    ModelsTheory (InductionTheory n) M ↔ ModelsFirstOrderISigma n M := by
  constructor
  · intro h m φ hφ v
    have hsentence := h _ ⟨m, φ, hφ, rfl⟩
    exact (holds_inductionInstance_iff φ v).mp ((holds_allVariables _).mp hsentence v)
  · rintro h ψ ⟨m, φ, hφ, rfl⟩
    apply (holds_allVariables _).mpr
    intro v
    exact (holds_inductionInstance_iff φ v).mpr (h φ hφ v)

def ISigmaTheory (n : ℕ) : Theory := ExpArithmeticTheory ∪ InductionTheory n

theorem modelsISigmaTheory_iff (n : ℕ) (M : Type*) [ExpArith M] :
    ModelsTheory (ISigmaTheory n) M ↔ ModelsFirstOrderISigma n M := by
  constructor
  · intro h
    apply (modelsInductionTheory_iff n M).mp
    exact fun φ hφ ↦ h φ (Or.inr hφ)
  · intro h φ hφ
    rcases hφ with hφ | hφ
    · exact modelsExpArithmeticTheory M φ hφ
    · exact (modelsInductionTheory_iff n M).mpr h φ hφ

end Pigeonhole_Principle.FirstOrderProof
