module

public import Pigeonhole_Principle.OracleCounterRegisterMacros
public import Pigeonhole_Principle.OracleCounterPrefix

@[expose] public section

set_option maxHeartbeats 1000000

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {r : ℕ}

@[reducible] def multiply (a : Fin 4 ↪ Fin r) : Routine r :=
  (clear (a 2)).seq ((clear (a 3)).seq ((move (a 0) (a 2)).seq
    («while» (a 2) (add (a 1) (a 0) (a 3)))))

@[reducible] def powerTwo (a : Fin 4 ↪ Fin r) : Routine r :=
  (clear (a 1)).seq ((clear (a 2)).seq ((clear (a 3)).seq
    ((move (a 0) (a 1)).seq ((inc (a 0)).seq
      («while» (a 1) ((copy (a 0) (a 2) (a 3)).seq (move (a 2) (a 0))))))))

variable {M : Type*} [ExpArith M] {Z : Set M}

private theorem subLeft_delta0 (hI0 : ModelsISigma 0 M ∅) (x : M) :
    Delta0Function (fun v : Fin 1 → M ↦ subM x (v 0)) := by
  have h := ((UniformBoundedFunction.subM (.var 0) (.var 1)).delta0 hI0).comp
    ![fun _ : Fin 1 → M ↦ x, fun v ↦ v 0]
    (by intro i; fin_cases i
        · exact .const x
        · exact .var 0)
  exact h.congr (fun _ ↦ rfl)

private theorem sub_sub_one {x j : M} (hj : j < x) :
    subM (subM x j) 1 = subM x (j + 1) := by
  rw [← subM_add_one_add_one hj, add_subM_cancel_right]

theorem Runs.multiply (hI : ModelsOracleISigma 1 M Z) (a : Fin 4 ↪ Fin r)
    (v : Fin r → M) : ∃ w : Fin r → M,
      Runs Z (multiply a) v w ∧ w (a 0) = v (a 0) * v (a 1) ∧
        w (a 2) = 0 ∧ w (a 3) = 0 ∧
          ∀ i, i ≠ a 0 → i ≠ a 2 → i ≠ a 3 → w i = v i := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let N := v (a 0)
  let Y := v (a 1)
  let v₁ := Function.update v (a 2) 0
  let v₂ := Function.update v₁ (a 3) 0
  let v₃ := Function.update (Function.update v₂ (a 0) 0) (a 2) (v₂ (a 2) + v₂ (a 0))
  let F : M → Fin r → M := fun j ↦
    Function.update (Function.update v₃ (a 2) (subM N j)) (a 0) (j * Y)
  have hF : ∀ k, Delta0Function (fun w : Fin 1 → M ↦ F (w 0) k) := by
    intro k
    by_cases hk0 : k = a 0
    · subst k
      simpa only [F, Function.update_self] using
        ((Delta0Function.var 0).mul (.const Y) : Delta0Function (fun w : Fin 1 → M ↦ w 0 * Y))
    · by_cases hk2 : k = a 2
      · subst k
        simpa [F, a.injective.eq_iff] using subLeft_delta0 hI0 N
      · simpa only [F, Function.update_of_ne hk0, Function.update_of_ne hk2] using
          (Delta0Function.const (v₃ k) : Delta0Function (fun _ : Fin 1 → M ↦ v₃ k))
  have hloop := runs_while_of_trajectory hI (a 2) (Routine.add (a 1) (a 0) (a 3))
    F hF N (fun j _ ↦ by simp [F, a.injective.eq_iff]) (by
      intro j hj
      let u := Function.update (F j) (a 2) (subM (F j (a 2)) 1)
      have he : Function.update (Function.update u (a 0) (u (a 0) + u (a 1))) (a 3) 0 =
          F (j + 1) := by
        funext k
        by_cases hk0 : k = a 0
        · subst k
          simp [u, F, v₃, v₂, v₁, Y, a.injective.eq_iff, add_mul]
        · by_cases hk2 : k = a 2
          · subst k
            simp [u, F, a.injective.eq_iff, sub_sub_one hj]
          · by_cases hk3 : k = a 3
            · subst k
              simp [u, F, v₃, v₂, a.injective.eq_iff]
            · simp [u, F, hk0, hk2, hk3]
      have hh := Runs.add hI (a 1) (a 0) (a 3)
        (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide)) u
      rw [he] at hh
      exact hh)
  have hF0 : F 0 = v₃ := by
    funext k
    by_cases hk0 : k = a 0
    · subst k
      simp [F, v₃, a.injective.eq_iff]
    · by_cases hk2 : k = a 2
      · subst k
        simp [F, v₃, v₂, v₁, N, a.injective.eq_iff]
      · simp [F, hk0, hk2]
  rw [hF0] at hloop
  have hrun : Runs Z (Routine.multiply a) v (F N) :=
    (Runs.clear hI (a 2) v).seq hI ((Runs.clear hI (a 3) v₁).seq hI
      ((Runs.move hI (a 0) (a 2) (a.injective.ne (by decide)) v₂).seq hI hloop))
  refine ⟨F N, hrun, ?_, ?_, ?_, ?_⟩
  · simp [F, N, Y]
  · simp [F, a.injective.eq_iff]
  · simp [F, v₃, v₂, a.injective.eq_iff]
  · intro i hi0 hi2 hi3
    simp [F, v₃, v₂, v₁, hi0, hi2, hi3]

theorem Runs.powerTwo (hI : ModelsOracleISigma 1 M Z) (a : Fin 4 ↪ Fin r)
    (v : Fin r → M) : ∃ w : Fin r → M,
      Runs Z (powerTwo a) v w ∧ w (a 0) = exp2 (v (a 0)) ∧
        w (a 1) = 0 ∧ w (a 2) = 0 ∧ w (a 3) = 0 ∧
          ∀ i, i ≠ a 0 → i ≠ a 1 → i ≠ a 2 → i ≠ a 3 → w i = v i := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let N := v (a 0)
  let v₁ := Function.update v (a 1) 0
  let v₂ := Function.update v₁ (a 2) 0
  let v₃ := Function.update v₂ (a 3) 0
  let v₄ := Function.update (Function.update v₃ (a 0) 0) (a 1) (v₃ (a 1) + v₃ (a 0))
  let v₅ := Function.update v₄ (a 0) (v₄ (a 0) + 1)
  let F : M → Fin r → M := fun j ↦
    Function.update (Function.update v₅ (a 1) (subM N j)) (a 0) (exp2 j)
  have hF : ∀ k, Delta0Function (fun w : Fin 1 → M ↦ F (w 0) k) := by
    intro k
    by_cases hk0 : k = a 0
    · subst k
      simpa only [F, Function.update_self] using
        ((Delta0Function.var 0).exp2 : Delta0Function (fun w : Fin 1 → M ↦ exp2 (w 0)))
    · by_cases hk1 : k = a 1
      · subst k
        simpa [F, a.injective.eq_iff] using subLeft_delta0 hI0 N
      · simpa only [F, Function.update_of_ne hk0, Function.update_of_ne hk1] using
          (Delta0Function.const (v₅ k) : Delta0Function (fun _ : Fin 1 → M ↦ v₅ k))
  have hloop := runs_while_of_trajectory hI (a 1)
    ((Routine.copy (a 0) (a 2) (a 3)).seq (Routine.move (a 2) (a 0))) F hF N
    (fun j _ ↦ by simp [F, a.injective.eq_iff]) (by
      intro j hj
      let u := Function.update (F j) (a 1) (subM (F j (a 1)) 1)
      let u' := Function.update (Function.update u (a 2) (u (a 0))) (a 3) 0
      have he : Function.update (Function.update u' (a 2) 0) (a 0) (u' (a 0) + u' (a 2)) =
          F (j + 1) := by
        funext k
        by_cases hk0 : k = a 0
        · subst k
          simp [u', u, F, a.injective.eq_iff, exp2_succ_eq_two_mul, two_mul]
        · by_cases hk1 : k = a 1
          · subst k
            simp [u', u, F, a.injective.eq_iff, sub_sub_one hj]
          · by_cases hk2 : k = a 2
            · subst k
              simp [u', u, F, v₅, v₄, v₃, v₂, a.injective.eq_iff]
            · by_cases hk3 : k = a 3
              · subst k
                simp [u', u, F, v₅, v₄, v₃, a.injective.eq_iff]
              · simp [u', u, F, hk0, hk1, hk2, hk3]
      have hh := (Runs.copy hI (a 0) (a 2) (a 3)
        (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide)) u).seq hI
          (Runs.move hI (a 2) (a 0) (a.injective.ne (by decide)) u')
      rw [he] at hh
      exact hh)
  have hF0 : F 0 = v₅ := by
    funext k
    by_cases hk0 : k = a 0
    · subst k
      simp [F, v₅, v₄, a.injective.eq_iff, exp2_zero]
    · by_cases hk1 : k = a 1
      · subst k
        simp [F, v₅, v₄, v₃, v₂, v₁, N, a.injective.eq_iff]
      · simp [F, hk0, hk1]
  rw [hF0] at hloop
  have hrun : Runs Z (Routine.powerTwo a) v (F N) :=
    (Runs.clear hI (a 1) v).seq hI ((Runs.clear hI (a 2) v₁).seq hI
      ((Runs.clear hI (a 3) v₂).seq hI
        ((Runs.move hI (a 0) (a 1) (a.injective.ne (by decide)) v₃).seq hI
          ((runs_inc hI0 Z (a 0) v₄).seq hI hloop))))
  refine ⟨F N, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F, N]
  · simp [F, a.injective.eq_iff]
  · simp [F, v₅, v₄, v₃, v₂, a.injective.eq_iff]
  · simp [F, v₅, v₄, v₃, a.injective.eq_iff]
  · intro i hi0 hi1 hi2 hi3
    simp [F, v₅, v₄, v₃, v₂, v₁, hi0, hi1, hi2, hi3]

end Pigeonhole_Principle.OracleCounter.Routine
