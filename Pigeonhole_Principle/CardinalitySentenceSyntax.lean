module

public import Pigeonhole_Principle.WPHPSentenceSyntax
public import Pigeonhole_Principle.CardinalityScheme

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

namespace CardinalitySentences

open SentenceFunctions UniformFormula WPHPSentences

noncomputable def injection {p q : ℕ} (θ : FOFormula (p + 2))
    (V : Fin p → UniformBoundedFunction.{u} q) (B : UniformBoundedFunction.{u} q) :
    UniformFormula.{u} q :=
  let X₂ := UniformBoundedFunction.var (Fin.last q).castSucc
  let Y₂ := UniformBoundedFunction.var (Fin.last (q + 1))
  let graph := relation θ (fun i ↦ lift (lift (V i))) X₂ Y₂
  let total := (((less Y₂ (lift (lift B))).and graph).ex).all
  let X := UniformBoundedFunction.var (Fin.natAdd q (0 : Fin 4))
  let X' := UniformBoundedFunction.var (Fin.natAdd q (1 : Fin 4))
  let Y := UniformBoundedFunction.var (Fin.natAdd q (2 : Fin 4))
  let Y' := UniformBoundedFunction.var (Fin.natAdd q (3 : Fin 4))
  let V' := fun i ↦ append (V i) 4
  let unique := ((less Y (append B 4)).imp ((less Y' (append B 4)).imp
    ((relation θ V' X Y).imp ((relation θ V' X' Y').imp
      (equivalent (equal X X') (equal Y Y')))))).allTuple
  total.and unique

theorem eval_injection {M : Type u} [ExpArith M] {p q : ℕ}
    (θ : FOFormula (p + 2)) (V : Fin p → UniformBoundedFunction.{u} q)
    (B : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (injection θ V B).eval v ↔ FormulaDomainInjection θ (fun i ↦ (V i).eval v) (B.eval v) := by
  simp only [injection, eval_and, eval_all, eval_imp, eval_less, eval_ex,
    eval_relation, eval_lift, UniformBoundedFunction.eval_var, Fin.snoc_last,
    Fin.snoc_castSucc, eval_allTuple, eval_equivalent, eval_equal, eval_append, Fin.append_right]
  apply and_congr Iff.rfl
  constructor
  · intro h x x' y hy y' hy' hxy hx'y'
    exact h ![x, x', y, y'] hy hy' hxy hx'y'
  · intro h w hy hy' hxy hx'y'
    exact h (w 0) (w 1) (w 2) hy (w 3) hy' hxy hx'y'

noncomputable def instancePredicate {p : ℕ} (θ : FOFormula (p + 2)) : UniformFormula.{u} (p + 1) :=
  let B := UniformBoundedFunction.var (Fin.last p)
  let V := fun j : Fin p ↦ UniformBoundedFunction.var j.castSucc
  (injection θ V B).not

noncomputable def sentence {p : ℕ} (θ : FOFormula (p + 2)) : FOFormula 0 :=
  allVariables (instancePredicate.{u} θ).formula

theorem holds_sentence {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} (θ : FOFormula (p + 2)) :
    FOHolds (sentence.{u} θ) (Fin.elim0 : Fin 0 → M) ↔
      ∀ v : Fin p → M, ∀ b : M, ¬FormulaDomainInjection θ v b := by
  rw [sentence, holds_allVariables]
  simp_rw [(instancePredicate θ).holds_iff hI0]
  simp only [instancePredicate, eval_not, eval_injection, UniformBoundedFunction.eval_var]
  constructor
  · intro h v b
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h (Fin.snoc v b)
  · intro h v
    exact h (fun j ↦ v j.castSucc) (v (Fin.last p))

end CardinalitySentences

def CARDTheory (n : ℕ) : Theory :=
  {ψ | ∃ (p : ℕ) (θ : FOFormula (p + 2)), θ.IsSigma n ∧
    ψ = CardinalitySentences.sentence.{u} θ}

theorem modelsCARDTheory_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (n : ℕ) :
    ModelsTheory (CARDTheory.{u} n) M ↔ ModelsCARD n M := by
  constructor
  · intro h p θ hθ
    exact (CardinalitySentences.holds_sentence hI0 θ).mp (h _ ⟨p, θ, hθ, rfl⟩)
  · rintro h ψ ⟨p, θ, hθ, rfl⟩
    exact (CardinalitySentences.holds_sentence hI0 θ).mpr (h θ hθ)

end Pigeonhole_Principle.FirstOrderProof
