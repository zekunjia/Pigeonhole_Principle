module

public import Pigeonhole_Principle.WPHPSentenceSyntax
public import Pigeonhole_Principle.GeneralizedPigeonhole

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

namespace GPHPSentences

open SentenceFunctions UniformFormula

noncomputable def sentence {p : ℕ} (θ : FOFormula (p + 2)) : FOFormula 0 :=
  let V := fun j : Fin p ↦ UniformBoundedFunction.var (Fin.natAdd 2 j)
  let C := UniformBoundedFunction.var (Fin.castAdd p (0 : Fin 2))
  let Y := UniformBoundedFunction.var (Fin.castAdd p (1 : Fin 2))
  (WPHPSentences.injection.{u} θ V Y C).not.allTuple.ex.all.formula

theorem holds_sentence {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} (θ : FOFormula (p + 2)) :
    FOHolds (sentence.{u} θ) (Fin.elim0 : Fin 0 → M) ↔
      ∀ c : M, ∃ y : M, ∀ v : Fin p → M, ¬ FormulaInjection θ v y c := by
  have henv (c y : M) : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) c) y = ![c, y] := by
    ext j
    fin_cases j <;> rfl
  unfold sentence
  rw [UniformFormula.holds_iff _ hI0]
  simp only [eval_all, eval_ex, eval_allTuple, eval_not, WPHPSentences.eval_injection,
    UniformBoundedFunction.eval_var, henv, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one]

end GPHPSentences

def GPHPTheory (n : ℕ) : Theory :=
  {ψ | ∃ (p : ℕ) (θ : FOFormula (p + 2)), θ.IsSigma n ∧ ψ = GPHPSentences.sentence.{u} θ}

theorem modelsGPHPTheory_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (n : ℕ) :
    ModelsTheory (GPHPTheory.{u} n) M ↔ ModelsGPHP n M := by
  constructor
  · intro h p θ hθ
    exact (GPHPSentences.holds_sentence hI0 θ).mp (h _ ⟨p, θ, hθ, rfl⟩)
  · rintro h ψ ⟨p, θ, hθ, rfl⟩
    exact (GPHPSentences.holds_sentence hI0 θ).mpr (h θ hθ)

end Pigeonhole_Principle.FirstOrderProof
