module

public import Pigeonhole_Principle.GroundSkolemTruth
public import Pigeonhole_Principle.GroundFormulaCodes

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith GroundCode

universe u
variable {M : Type u} [ExpArith M] {hPA : ModelsFirstOrderPA M} {K : ℕ} {decode : ℕ → Schema}

theorem Fragment.assignment_definable (D : Fragment hPA K decode) :
    FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ D.assignment) := by
  have hI0 : ModelsISigma 0 M ∅ := hPA.isSigma0
  let fst (v : Fin 1 → M) := mUnpair1 (v 0)
  let snd (v : Fin 1 → M) := mUnpair2 (v 0)
  let l (v : Fin 1 → M) := mUnpair1 (snd v)
  let r (v : Fin 1 → M) := mUnpair2 (snd v)
  have hR : FirstOrderDefinable (fun v : Fin 3 → M ↦ Fragment.relation (v 0) (v 1) (v 2)) :=
    .of_delta0 ((((Delta0Function.var 0).eq (.const 0)).and ((Delta0Function.var 1).eq (.var 2))).or
      (((Delta0Function.var 0).eq (.const 1)).and ((Delta0Function.var 1).le (.var 2))))
  have hsnd : Delta0Function snd := .unpairRight hI0 (.var 0)
  exact hR.comp ![fst,fun v ↦ D.val (l v),fun v ↦ D.val (r v)] (by
    intro j; fin_cases j
    · exact .of_delta0 (.unpairLeft hI0 (.var 0))
    · exact D.evaluation.definable.comp ![l] (by intro k; fin_cases k; exact .of_delta0 (.unpairLeft hI0 hsnd))
    · exact D.evaluation.definable.comp ![r] (by intro k; fin_cases k; exact .of_delta0 (.unpairRight hI0 hsnd)))

private theorem data_lt_form (m tag data : ℕ) : data < GroundCode.formNode m tag data :=
  (le_mPair_right modelsFirstOrderPA_nat.isSigma0 m data).trans_lt
    ((le_mPair_right modelsFirstOrderPA_nat.isSigma0 tag _).trans_lt (Nat.lt_succ_self _))

theorem supported_of_key {m : ℕ} (φ : FOFormula m) {K : ℕ} (h : formulaKey φ < K) :
    supported formulaKey K φ := by
  cases φ with
  | falsum | eq | le => simp [supported]
  | mem i _ => exact i.elim0
  | imp φ ψ =>
    rw [supported]
    rw [formulaKey] at h
    have hb := (data_lt_form _ _ _).trans h
    exact ⟨supported_of_key φ ((le_mPair_left modelsFirstOrderPA_nat.isSigma0 _ _).trans_lt hb),
      supported_of_key ψ ((le_mPair_right modelsFirstOrderPA_nat.isSigma0 _ _).trans_lt hb)⟩
  | all ψ =>
    rw [supported]
    rw [formulaKey] at h
    have hb := (data_lt_form _ _ _).trans h
    exact ⟨hb,supported_of_key ψ hb⟩
termination_by sizeOf φ

end Pigeonhole_Principle.UniversalSequence.Ground
