module

public import Pigeonhole_Principle.OrdinaryRelativeSyntax
public import Pigeonhole_Principle.OrdinaryArithmeticIdentification

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open FFL FFL.FirstOrder
open OrdinaryArithmetic

universe u

attribute [local instance] OrdinaryArithmetic.reduct

theorem translateTerm_isOrdinary {ξ : Type*} {n q : ℕ}
    (ρ : ξ → L2Term q) (σ : Fin n → L2Term q)
    (hρ : ∀ i, TermIsOrdinary (ρ i)) (hσ : ∀ i, TermIsOrdinary (σ i))
    (t : ArithmeticSemiterm ξ n) : TermIsOrdinary (translateTerm ρ σ t) := by
  induction t with
  | bvar i => exact hσ i
  | fvar i => exact hρ i
  | func f w ih =>
      cases f
      · trivial
      · trivial
      · exact ⟨ih 0, ih 1⟩
      · exact ⟨ih 0, ih 1⟩

theorem liftBounds_isOrdinary {n q : ℕ} (σ : Fin n → L2Term q)
    (hσ : ∀ i, TermIsOrdinary (σ i)) : ∀ i, TermIsOrdinary (liftBounds σ i) := by
  intro i
  cases i using Fin.cases
  · trivial
  · exact (hσ _).lift

private theorem bdAllLt_isOrdinary {m k : ℕ} {φ : L2Formula (m + 1) k}
    {t : L2Term m} (hφ : FormulaIsOrdinary φ) (ht : TermIsOrdinary t) :
    FormulaIsOrdinary (.bdAllLt t φ) := by
  have hl : FormulaIsOrdinary (L2Formula.lt (.var (Fin.last m)) t.lift : L2Formula (m + 1) k) :=
    ⟨⟨ht.lift, trivial⟩, trivial⟩
  exact (show FormulaIsOrdinary (.imp (.lt (.var (Fin.last m)) t.lift) φ) from
    ⟨hl, hφ⟩).bdAllLe ht

private theorem bdExLt_isOrdinary {m k : ℕ} {φ : L2Formula (m + 1) k}
    {t : L2Term m} (hφ : FormulaIsOrdinary φ) (ht : TermIsOrdinary t) :
    FormulaIsOrdinary (.bdExLt t φ) := by
  have hl : FormulaIsOrdinary (L2Formula.lt (.var (Fin.last m)) t.lift : L2Formula (m + 1) k) :=
    ⟨⟨ht.lift, trivial⟩, trivial⟩
  exact (hl.and hφ).bdExLe ht

theorem exists_bounded_ordinary_translation {ξ : Type*} {n : ℕ}
    {φ : ArithmeticSemiformula ξ n} (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    ∀ {q : ℕ} (ρ : ξ → L2Term q) (σ : Fin n → L2Term q),
      (∀ i, TermIsOrdinary (ρ i)) → (∀ i, TermIsOrdinary (σ i)) →
      ∃ ψ : FOFormula q, ψ.IsSigma0 ∧ FormulaIsOrdinary ψ ∧ Represents.{u} φ ρ σ ψ := by
  intro q ρ σ hρ hσ
  refine Bounding.Closure.arithmetic_induction (P := fun n φ ↦
    ∀ {q : ℕ} (ρ : ξ → L2Term q) (σ : Fin n → L2Term q),
      (∀ i, TermIsOrdinary (ρ i)) → (∀ i, TermIsOrdinary (σ i)) →
      ∃ ψ : FOFormula q, ψ.IsSigma0 ∧ FormulaIsOrdinary ψ ∧ Represents.{u} φ ρ σ ψ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n φ hφ ρ σ hρ hσ
  · intro n q ρ σ _ _
    refine ⟨.top, .top, ⟨trivial, trivial⟩, ?_⟩
    intro M _ v
    simp [FOHolds]
  · intro n q ρ σ _ _
    refine ⟨.falsum, .falsum, trivial, ?_⟩
    intro M _ v
    simp [FOHolds]
  · intro n t₁ t₂ q ρ σ hρ hσ
    refine ⟨.eq (translateTerm ρ σ t₁) (translateTerm ρ σ t₂), .eq _ _,
      ⟨translateTerm_isOrdinary ρ σ hρ hσ t₁, translateTerm_isOrdinary ρ σ hρ hσ t₂⟩, ?_⟩
    intro M _ v
    change (translateTerm ρ σ t₁).eval v = (translateTerm ρ σ t₂).eval v ↔ _
    simp only [eval_translateTerm, Semiformula.eval_rel, Function.comp_def]
    rfl
  · intro n t₁ t₂ q ρ σ hρ hσ
    refine ⟨(L2Formula.eq (translateTerm ρ σ t₁) (translateTerm ρ σ t₂)).not,
      (L2Formula.IsSigma0.eq _ _).not,
      FormulaIsOrdinary.not ⟨translateTerm_isOrdinary ρ σ hρ hσ t₁,
        translateTerm_isOrdinary ρ σ hρ hσ t₂⟩, ?_⟩
    intro M _ v
    simp only [FOHolds, L2Formula.holds_not, L2Formula.holds_eq, eval_translateTerm,
      Semiformula.eval_nrel, Function.comp_def]
    rfl
  · intro n t₁ t₂ q ρ σ hρ hσ
    refine ⟨.lt (translateTerm ρ σ t₁) (translateTerm ρ σ t₂), .lt _ _,
      FormulaIsOrdinary.not ⟨translateTerm_isOrdinary ρ σ hρ hσ t₂,
        translateTerm_isOrdinary ρ σ hρ hσ t₁⟩, ?_⟩
    intro M _ v
    simp only [FOHolds, L2Formula.holds_lt, eval_translateTerm,
      Semiformula.eval_rel, Function.comp_def]
    rfl
  · intro n t₁ t₂ q ρ σ hρ hσ
    refine ⟨(L2Formula.lt (translateTerm ρ σ t₁) (translateTerm ρ σ t₂)).not,
      (L2Formula.IsSigma0.lt _ _).not,
      FormulaIsOrdinary.not (FormulaIsOrdinary.not
        ⟨translateTerm_isOrdinary ρ σ hρ hσ t₂, translateTerm_isOrdinary ρ σ hρ hσ t₁⟩), ?_⟩
    intro M _ v
    simp only [FOHolds, L2Formula.holds_not, L2Formula.holds_lt, eval_translateTerm,
      Semiformula.eval_nrel, Function.comp_def]
    rfl
  · intro n φ χ _ _ ihφ ihχ q ρ σ hρ hσ
    obtain ⟨ψ, hψ, hoψ, heψ⟩ := ihφ ρ σ hρ hσ
    obtain ⟨θ, hθ, hoθ, heθ⟩ := ihχ ρ σ hρ hσ
    refine ⟨ψ.and θ, hψ.and hθ, hoψ.and hoθ, ?_⟩
    intro M _ v
    exact (L2Formula.holds_and ψ θ v _).trans (and_congr (heψ M v) (heθ M v))
  · intro n φ χ _ _ ihφ ihχ q ρ σ hρ hσ
    obtain ⟨ψ, hψ, hoψ, heψ⟩ := ihφ ρ σ hρ hσ
    obtain ⟨θ, hθ, hoθ, heθ⟩ := ihχ ρ σ hρ hσ
    refine ⟨ψ.or θ, hψ.or hθ, hoψ.or hoθ, ?_⟩
    intro M _ v
    exact (L2Formula.holds_or ψ θ v _).trans (or_congr (heψ M v) (heθ M v))
  · intro n t φ _ ih q ρ σ hρ hσ
    obtain ⟨ψ, hψ, hoψ, heψ⟩ := ih (fun x ↦ (ρ x).lift) (liftBounds σ)
      (fun x ↦ (hρ x).lift) (liftBounds_isOrdinary σ hσ)
    refine ⟨.bdAllLt (translateTerm ρ σ t) ψ, hψ.bdAllLt _,
      bdAllLt_isOrdinary hoψ (translateTerm_isOrdinary ρ σ hρ hσ t), ?_⟩
    intro M _ v
    change FOHolds (.bdAllLt (translateTerm ρ σ t) ψ) v ↔ (φ.ballLT t).Eval _ _
    simp only [FOHolds, L2Formula.holds_bdAllLt, Semiformula.eval_ballLT, eval_translateTerm]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    simpa only [eval_liftBounds, eval_liftFree] using heψ M (Fin.snoc v x)
  · intro n t φ _ ih q ρ σ hρ hσ
    obtain ⟨ψ, hψ, hoψ, heψ⟩ := ih (fun x ↦ (ρ x).lift) (liftBounds σ)
      (fun x ↦ (hρ x).lift) (liftBounds_isOrdinary σ hσ)
    refine ⟨.bdExLt (translateTerm ρ σ t) ψ, hψ.bdExLt _,
      bdExLt_isOrdinary hoψ (translateTerm_isOrdinary ρ σ hρ hσ t), ?_⟩
    intro M _ v
    change FOHolds (.bdExLt (translateTerm ρ σ t) ψ) v ↔ (φ.bexsLT t).Eval _ _
    simp only [FOHolds, L2Formula.holds_bdExLt, Semiformula.eval_bexsLT, eval_translateTerm]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    simpa only [eval_liftBounds, eval_liftFree] using heψ M (Fin.snoc v x)

theorem exists_exponentialGraph :
    ∃ φ : FOFormula 2, φ.IsSigma0 ∧ FormulaIsOrdinary φ ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M) (x y : M),
        FOHolds φ ![x, y] ↔ y = ExpArith.exp2 x := by
  have hb : ℬ[<, ℒₒᵣ].Closure Arithmetic.exponentialDef.val :=
    Bounding.Hierarchy.zero_iff_bounded.mp Arithmetic.exponentialDef.sigma_prop
  obtain ⟨φ, hφ, hoφ, heφ⟩ := exists_bounded_ordinary_translation hb
    (q := 2) (fun e : Empty ↦ e.elim) (fun i ↦ .var i)
    (fun e ↦ e.elim) (fun _ ↦ trivial)
  refine ⟨φ, hφ, hoφ, ?_⟩
  intro M _ hI x y
  let _ := reduct_modelsISigma hI
  have hf : (fun e : Empty ↦ (e.elim : L2Term 2).eval ![x, y]) = Empty.elim :=
    funext fun e ↦ e.elim
  have he := heφ M ![x, y]
  simp only [L2Term.eval_var, hf] at he
  have hg : FOHolds φ ![x, y] ↔ Arithmetic.Exponential x y := he.trans (by simp)
  rw [hg]
  constructor
  · intro h
    exact h.uniq (exponential_original hI.zero x)
  · intro h
    rw [h]
    exact exponential_original hI.zero x

noncomputable def exponentialGraph : FOFormula 2 := Classical.choose exists_exponentialGraph.{u}

theorem exponentialGraph_isSigma0 : exponentialGraph.{u}.IsSigma0 :=
  (Classical.choose_spec exists_exponentialGraph.{u}).1

theorem exponentialGraph_isOrdinary : FormulaIsOrdinary exponentialGraph.{u} :=
  (Classical.choose_spec exists_exponentialGraph.{u}).2.1

theorem exponentialGraph_iff {M : Type u} [ExpArith M]
    (hI : ModelsFirstOrderISigma 1 M) (x y : M) :
    FOHolds exponentialGraph.{u} ![x, y] ↔ y = ExpArith.exp2 x :=
  (Classical.choose_spec exists_exponentialGraph.{u}).2.2 M hI x y

end Pigeonhole_Principle.OrdinaryRelative
