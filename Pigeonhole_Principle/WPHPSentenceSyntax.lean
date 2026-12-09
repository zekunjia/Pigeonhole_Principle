module

public import Pigeonhole_Principle.RamseySentenceSyntax
public import Pigeonhole_Principle.WitnessSystems

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderProof

universe u

namespace WPHPSentences

open SentenceFunctions UniformFormula

def equal {q : ℕ} (F G : UniformBoundedFunction.{u} q) : UniformFormula.{u} q :=
  of_bounded (UniformBoundedPredicate.eq F G)

def equivalent {q : ℕ} (P Q : UniformFormula.{u} q) : UniformFormula.{u} q :=
  (P.imp Q).and (Q.imp P)

def relation {p q : ℕ} (θ : FOFormula (p + 2))
    (V : Fin p → UniformBoundedFunction.{u} q) (X Y : UniformBoundedFunction.{u} q) :
    UniformFormula.{u} q := (of_formula θ).comp (Fin.snoc (Fin.snoc V X) Y)

@[simp] theorem eval_equal {M : Type u} [ExpArith M] {q : ℕ}
    (F G : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (equal F G).eval v ↔ F.eval v = G.eval v := Iff.rfl

@[simp] theorem eval_equivalent {M : Type u} [ExpArith M] {q : ℕ}
    (P Q : UniformFormula.{u} q) (v : Fin q → M) :
    (equivalent P Q).eval v ↔ (P.eval v ↔ Q.eval v) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

@[simp] theorem eval_relation {M : Type u} [ExpArith M] {p q : ℕ}
    (θ : FOFormula (p + 2)) (V : Fin p → UniformBoundedFunction.{u} q)
    (X Y : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (relation θ V X Y).eval v ↔
      FOHolds θ (Fin.snoc (Fin.snoc (fun i ↦ (V i).eval v) (X.eval v)) (Y.eval v)) := by
  change FOHolds θ (fun i ↦ ((Fin.snoc (Fin.snoc V X) Y :
    Fin (p + 2) → UniformBoundedFunction.{u} q) i).eval v) ↔ _
  have henv : (fun i ↦ ((Fin.snoc (Fin.snoc V X) Y :
      Fin (p + 2) → UniformBoundedFunction.{u} q) i).eval v) =
      Fin.snoc (Fin.snoc (fun i ↦ (V i).eval v) (X.eval v)) (Y.eval v) := by
    ext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast i => cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [henv]

noncomputable def injection {p q : ℕ} (θ : FOFormula (p + 2))
    (V : Fin p → UniformBoundedFunction.{u} q) (A B : UniformBoundedFunction.{u} q) :
    UniformFormula.{u} q :=
  let X₁ := UniformBoundedFunction.var (Fin.last q)
  let X₂ := UniformBoundedFunction.var (Fin.last q).castSucc
  let Y₂ := UniformBoundedFunction.var (Fin.last (q + 1))
  let graph := relation θ (fun i ↦ lift (lift (V i))) X₂ Y₂
  let total := ((less X₁ (lift A)).imp
    (((less Y₂ (lift (lift B))).and graph).ex)).all
  let X := UniformBoundedFunction.var (Fin.natAdd q (0 : Fin 4))
  let X' := UniformBoundedFunction.var (Fin.natAdd q (1 : Fin 4))
  let Y := UniformBoundedFunction.var (Fin.natAdd q (2 : Fin 4))
  let Y' := UniformBoundedFunction.var (Fin.natAdd q (3 : Fin 4))
  let V' := fun i ↦ append (V i) 4
  let unique := ((less X (append A 4)).imp ((less X' (append A 4)).imp
    ((less Y (append B 4)).imp ((less Y' (append B 4)).imp
      ((relation θ V' X Y).imp ((relation θ V' X' Y').imp
        (equivalent (equal X X') (equal Y Y')))))))).allTuple
  total.and unique

theorem eval_injection {M : Type u} [ExpArith M] {p q : ℕ}
    (θ : FOFormula (p + 2)) (V : Fin p → UniformBoundedFunction.{u} q)
    (A B : UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (injection θ V A B).eval v ↔ FormulaInjection θ (fun i ↦ (V i).eval v) (A.eval v) (B.eval v) := by
  simp only [injection, eval_and, eval_all, eval_imp, eval_less, eval_ex,
    eval_relation, eval_lift, UniformBoundedFunction.eval_var, Fin.snoc_last,
    Fin.snoc_castSucc, eval_allTuple, eval_equivalent, eval_equal, eval_append, Fin.append_right]
  apply and_congr Iff.rfl
  constructor
  · intro h x hx x' hx' y hy y' hy' hxy hx'y'
    exact h ![x, x', y, y'] hx hx' hy hy' hxy hx'y'
  · intro h w hx hx' hy hy' hxy hx'y'
    exact h (w 0) hx (w 1) hx' (w 2) hy (w 3) hy' hxy hx'y'

noncomputable def instancePredicate {p : ℕ} (θ : FOFormula (p + 2)) : UniformFormula.{u} (p + 1) :=
  let H := UniformBoundedFunction.var (Fin.last p)
  let V := fun j : Fin p ↦ UniformBoundedFunction.var j.castSucc
  (less (.const 0) H).imp (injection θ V ((UniformBoundedFunction.const 2).mul H) H).not

noncomputable def sentence {p : ℕ} (θ : FOFormula (p + 2)) : FOFormula 0 :=
  allVariables (instancePredicate.{u} θ).formula

theorem holds_sentence {M : Type u} [ExpArith M] (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} (θ : FOFormula (p + 2)) :
    FOHolds (sentence.{u} θ) (Fin.elim0 : Fin 0 → M) ↔
      ∀ v : Fin p → M, ∀ h : M, 0 < h → ¬ FormulaInjection θ v (2 * h) h := by
  rw [sentence, holds_allVariables]
  simp_rw [(instancePredicate θ).holds_iff hI0]
  simp only [instancePredicate, eval_imp, eval_less, eval_not, eval_injection,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_mul, Nat.cast_zero, Nat.cast_ofNat]
  constructor
  · intro h v a
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h (Fin.snoc v a)
  · intro h v
    exact h (fun j ↦ v j.castSucc) (v (Fin.last p))

end WPHPSentences

def WPHPTheory (n : ℕ) : Theory :=
  {ψ | ∃ (p : ℕ) (θ : FOFormula (p + 2)), θ.IsSigma n ∧ ψ = WPHPSentences.sentence.{u} θ}

theorem modelsWPHPTheory_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (n : ℕ) :
    ModelsTheory (WPHPTheory.{u} n) M ↔ ModelsWPHP n M := by
  constructor
  · intro h p θ hθ
    exact (WPHPSentences.holds_sentence hI0 θ).mp (h _ ⟨p, θ, hθ, rfl⟩)
  · rintro h ψ ⟨p, θ, hθ, rfl⟩
    exact (WPHPSentences.holds_sentence hI0 θ).mpr (h θ hθ)

end Pigeonhole_Principle.FirstOrderProof
