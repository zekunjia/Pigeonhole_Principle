module

public import Pigeonhole_Principle.OrdinaryArithmeticTranslation

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FFL.FirstOrder

universe u

attribute [local instance] reduct

theorem exists_finite_translation {n s : ℕ} {b : Bool}
    {φ : ArithmeticSemiproposition n} (hφ : ordinaryBlockHierarchy b s φ) :
    ∃ ψ : FOFormula (φ.fvSup + n), L2Formula.IsHier b s ψ ∧
      ∀ (M : Type u) [ExpArith M] (f : ℕ → M) (v : Fin n → M),
        FOHolds ψ (Fin.append (fun i : Fin φ.fvSup ↦ f i) v) ↔ φ.Eval v f := by
  let ρ : ℕ → L2Term (φ.fvSup + n) := fun i ↦
    if h : i < φ.fvSup then .var (Fin.castAdd n ⟨i, h⟩) else .zero
  let σ : Fin n → L2Term (φ.fvSup + n) := fun i ↦ .var (Fin.natAdd φ.fvSup i)
  obtain ⟨ψ, hψ, heψ⟩ := exists_block_translation hφ ρ σ
  refine ⟨ψ, hψ, ?_⟩
  intro M _ f v
  have hb : (fun i ↦ (σ i).eval (Fin.append (fun j : Fin φ.fvSup ↦ f j) v)) = v := by
    funext i
    simp only [σ, L2Term.eval_var, Fin.append_right]
  rw [heψ M, hb]
  apply Semiformula.eval_iff_of_funEqOn
  intro i hi
  simp only [ρ, dite_eq_left (Semiformula.lt_fvSup_of_fvar? hi), L2Term.eval_var]
  exact Fin.append_left _ _ _

theorem exists_semisentence_translation {n s : ℕ} {b : Bool}
    {φ : ArithmeticSemisentence n} (hφ : ordinaryBlockHierarchy b s φ) :
    ∃ ψ : FOFormula n, L2Formula.IsHier b s ψ ∧
      ∀ (M : Type u) [ExpArith M] (v : Fin n → M),
        FOHolds ψ v ↔ φ.Evalb v := by
  obtain ⟨ψ, hψ, heψ⟩ := exists_block_translation hφ
    (fun e : Empty ↦ e.elim) L2Term.var
  refine ⟨ψ, hψ, ?_⟩
  intro M _ v
  have hf : (fun e : Empty ↦ ((fun a : Empty ↦ a.elim) e : L2Term n).eval v) = Empty.elim := by
    funext e
    exact e.elim
  simpa only [L2Term.eval_var, hf] using heψ M v

end Pigeonhole_Principle.OrdinaryArithmetic
