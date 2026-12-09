module

public import Pigeonhole_Principle.ElementaryEmbeddings
public import Pigeonhole_Principle.ArithDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem modelsFirstOrderISigma_of_initial_elementary {r : ℕ}
    (hN : ModelsFirstOrderISigma r N) {e : M → N}
    (he : IsSigmaElementary r e)
    (hinit : ∀ (x : M) (y : N), y ≤ e x → ∃ z : M, e z = y) :
    ModelsFirstOrderISigma r M := by
  intro p φ hφ v hzero hstep a
  by_contra hnot
  have hdef : SigmaDefinable r
      (fun w : Fin 1 → N ↦ FOHolds φ (Fin.snoc (e ∘ v) (w 0))) := by
    apply (SigmaDefinable.of_formula_params φ hφ (e ∘ v)).congr
    intro w
    have hw : w = ![w 0] := by ext j; fin_cases j; rfl
    rw [hw]
    simp only [Fin.append_right_eq_snoc, Matrix.cons_val_zero]
  have hbad : ¬ FOHolds φ (Fin.snoc (e ∘ v) (e a)) := by
    intro ha
    apply hnot
    apply (he.sigma hφ (Fin.snoc v a)).mpr
    simpa only [Fin.comp_snoc] using ha
  obtain ⟨x, hx, hmin⟩ := hdef.not.exists_least hN ⟨e a, hbad⟩
  have hxa : x ≤ e a := by
    by_contra h
    exact hmin (e a) (not_le.mp h) hbad
  obtain ⟨x', hx'⟩ := hinit a x hxa
  have hnot' : ¬ FOHolds φ (Fin.snoc v x') := by
    intro h
    apply hx
    have ht := (he.sigma hφ (Fin.snoc v x')).mp h
    simpa only [Fin.comp_snoc, Matrix.cons_val_zero, hx'] using ht
  have hpos : 0 < x' := lt_of_le_of_ne zero_le (fun hz ↦ hnot' (hz ▸ hzero))
  obtain ⟨y, hy⟩ := exists_add_of_le (show (1 : M) ≤ x' by
    simpa only [zero_add] using ExpArith.add_one_le_iff.mpr hpos)
  have hxy : x' = y + 1 := hy.trans (add_comm 1 y)
  have hyx : e y < x := by
    rw [← hx', hxy]
    exact (he.lt_iff y (y + 1)).mp (ExpArith.lt_add_one y)
  have hgood : FOHolds φ (Fin.snoc v y) := by
    apply (he.sigma hφ (Fin.snoc v y)).mpr
    rw [Fin.comp_snoc]
    exact not_not.mp (hmin (e y) hyx)
  exact hnot' (hxy ▸ hstep y hgood)

end Pigeonhole_Principle
