module

public import Pigeonhole_Principle.InternalSumsWeights

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem internal_dyadic_geometric_bound (hI0 : ModelsISigma 0 M ∅)
    {E i B : M} {f F : M → M}
    (hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)))
    (hs : IsInternalSum E f F)
    (hb : ∀ e < E, exp2 (i + e + 1) * f e ≤ B) :
    exp2 i * F E ≤ B := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ≤ E →
      exp2 (i + v 0) * F (v 0) + B ≤ B * exp2 (v 0)) :=
    ((Delta0Function.var 0).le (.const E)).imp
      (((((Delta0Function.const i).add (.var 0)).exp2.mul hF).add (.const B)).le
        ((Delta0Function.const B).mul (Delta0Function.var 0).exp2))
  have hz : (0 : M) ≤ E → exp2 (i + 0) * F 0 + B ≤ B * exp2 0 := by
    intro _
    simp only [hs.1, mul_zero, zero_add, exp2_zero, mul_one, le_refl]
  have hstep (e : M)
      (he : e ≤ E → exp2 (i + e) * F e + B ≤ B * exp2 e)
      (heE : e + 1 ≤ E) :
      exp2 (i + (e + 1)) * F (e + 1) + B ≤ B * exp2 (e + 1) := by
    have he' : e < E := add_one_le_iff.mp heE
    have hprev := mul_le_mul_of_nonneg_left (he he'.le) (zero_le (a := (2 : M)))
    have hnew := hb e he'
    rw [hs.2 e he', ← add_assoc, exp2_succ_eq_two_mul, exp2_succ_eq_two_mul]
    rw [exp2_succ_eq_two_mul] at hnew
    calc
      2 * exp2 (i + e) * (F e + f e) + B =
          2 * exp2 (i + e) * F e + (2 * exp2 (i + e) * f e + B) := by ring
      _ ≤ 2 * exp2 (i + e) * F e + (B + B) := add_le_add_right (add_le_add_left hnew B) _
      _ = 2 * (exp2 (i + e) * F e + B) := by ring
      _ ≤ 2 * (B * exp2 e) := hprev
      _ = B * (2 * exp2 e) := by ring
  have hfinal := hd.induction hI0 hz hstep E le_rfl
  have hle : exp2 (i + E) * F E ≤ B * exp2 E :=
    le_trans (le_add_of_nonneg_right zero_le) hfinal
  apply (mul_le_mul_iff_right₀ (exp2_pos E)).mp
  calc
    exp2 E * (exp2 i * F E) = exp2 (i + E) * F E := by rw [exp2_add]; ring
    _ ≤ B * exp2 E := hle
    _ = exp2 E * B := mul_comm _ _

end Pigeonhole_Principle
