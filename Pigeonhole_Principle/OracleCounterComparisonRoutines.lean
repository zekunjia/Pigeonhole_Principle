module

public import Pigeonhole_Principle.OracleCounterRegisterMacros
public import Pigeonhole_Principle.OracleCounterBranches
public import Pigeonhole_Principle.OracleProgramEvaluation

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {r : ℕ}

@[reducible] def subtractCounter (dst counter : Fin r) : Routine r := «while» counter (dec dst)

@[reducible] def zeroTest (i : Fin r) : Routine r := branchZero i (inc i) (clear i)

@[reducible] def lessEqual (a : Fin 5 ↪ Fin r) : Routine r :=
  (copy (a 1) (a 0) (a 4)).seq ((copy (a 2) (a 3) (a 4)).seq
    ((subtractCounter (a 0) (a 3)).seq (zeroTest (a 0))))

def swapInputs (a : Fin 5 ↪ Fin r) : Fin 5 ↪ Fin r :=
  (Equiv.swap (1 : Fin 5) 2).toEmbedding.trans a

@[simp] theorem swapInputs_zero (a : Fin 5 ↪ Fin r) : swapInputs a 0 = a 0 := by
  simp [swapInputs, Equiv.swap_apply_def]
@[simp] theorem swapInputs_one (a : Fin 5 ↪ Fin r) : swapInputs a 1 = a 2 := by
  simp [swapInputs]
@[simp] theorem swapInputs_two (a : Fin 5 ↪ Fin r) : swapInputs a 2 = a 1 := by
  simp [swapInputs]
@[simp] theorem swapInputs_three (a : Fin 5 ↪ Fin r) : swapInputs a 3 = a 3 := by
  simp [swapInputs, Equiv.swap_apply_def]
@[simp] theorem swapInputs_four (a : Fin 5 ↪ Fin r) : swapInputs a 4 = a 4 := by
  simp [swapInputs, Equiv.swap_apply_def]

@[reducible] def equal (a : Fin 5 ↪ Fin r) : Routine r :=
  (lessEqual a).seq (branchZero (a 0) skip (lessEqual (swapInputs a)))

variable {M : Type*} [ExpArith M] {Z : Set M}

private theorem sub_const_definable (hI0 : ModelsISigma 0 M ∅) (x : M) :
    Delta0Function (fun v : Fin 1 → M ↦ subM x (v 0)) := by
  have h := ((UniformBoundedFunction.subM (.var 0) (.var 1)).delta0 hI0).comp
    ![fun _ : Fin 1 → M ↦ x, fun v ↦ v 0]
    (by intro i; fin_cases i
        · exact .const x
        · exact .var 0)
  exact h.congr (fun _ ↦ rfl)

private theorem sub_sub_one (x j : M) : subM (subM x j) 1 = subM x (j + 1) := by
  by_cases hj : j < x
  · rw [← subM_add_one_add_one hj, add_subM_cancel_right]
  · have hxj : x ≤ j := le_of_not_gt hj
    rw [subM_eq_zero_of_le hxj, subM_eq_zero_of_le (show (0 : M) ≤ 1 from zero_le),
      subM_eq_zero_of_le (hxj.trans le_self_add)]

private theorem sub_zero_iff (x y : M) : subM x y = 0 ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hxy
    have hyx : y < x := lt_of_not_ge hxy
    have hpos : 0 < subM x y := by
      rw [← subM_add_one_add_one hyx]
      exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
    exact (ne_of_gt hpos) h
  · exact subM_eq_zero_of_le

theorem Runs.subtractCounter (hI : ModelsOracleISigma 1 M Z) (dst counter : Fin r)
    (hne : dst ≠ counter) (v : Fin r → M) :
    Runs Z (subtractCounter dst counter) v
      (Function.update (Function.update v dst (subM (v dst) (v counter))) counter 0) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let F : M → Fin r → M := fun j ↦
    Function.update (Function.update v dst (subM (v dst) j)) counter (subM (v counter) j)
  have hF : ∀ k, Delta0Function (fun w : Fin 1 → M ↦ F (w 0) k) := by
    intro k
    by_cases hkc : k = counter
    · subst k
      simpa only [F, Function.update_self] using sub_const_definable hI0 (v counter)
    · by_cases hkd : k = dst
      · subst k
        simpa only [F, Function.update_of_ne hne, Function.update_self] using
          sub_const_definable hI0 (v dst)
      · simpa only [F, Function.update_of_ne hkc, Function.update_of_ne hkd] using
          (Delta0Function.const (v k) : Delta0Function (fun _ : Fin 1 → M ↦ v k))
  have hh := runs_while_of_trajectory hI counter (dec dst) F hF (v counter)
    (fun j _ ↦ by simp [F]) (by
      intro j _
      let u := Function.update (F j) counter (subM (F j counter) 1)
      have he : Function.update u dst (subM (u dst) 1) = F (j + 1) := by
        funext k
        by_cases hkd : k = dst
        · subst k
          simp [u, F, hne, sub_sub_one]
        · by_cases hkc : k = counter
          · subst k
            simp [u, F, Ne.symm hne, sub_sub_one]
          · simp [u, F, hkd, hkc]
      have hh := runs_dec hI0 Z dst u
      rw [he] at hh
      exact hh)
  simpa [F, subtractCounter] using hh

theorem Runs.zeroTest (hI : ModelsOracleISigma 1 M Z) (i : Fin r) (v : Fin r → M) :
    Runs Z (zeroTest i) v (Function.update v i (OracleProgram.truthValue (v i = 0))) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  by_cases hi : v i = 0
  · have hh := Runs.branchZero_zero hI i hi (runs_inc hI0 Z i v) (B := Routine.clear i)
    simpa only [zeroTest, OracleProgram.truthValue, hi, ite_true, zero_add] using hh
  · have hh := Runs.branchZero_nonzero hI i hi (Runs.clear hI i v) (A := inc i)
    simpa only [zeroTest, OracleProgram.truthValue, hi, ite_false] using hh

theorem Runs.lessEqual (hI : ModelsOracleISigma 1 M Z) (a : Fin 5 ↪ Fin r)
    (v : Fin r → M) : ∃ w : Fin r → M,
      Runs Z (lessEqual a) v w ∧
      w (a 0) = OracleProgram.truthValue (v (a 1) ≤ v (a 2)) ∧
      w (a 3) = 0 ∧ w (a 4) = 0 ∧
      ∀ i, i ≠ a 0 → i ≠ a 3 → i ≠ a 4 → w i = v i := by
  classical
  let v₁ := Function.update (Function.update v (a 0) (v (a 1))) (a 4) 0
  let v₂ := Function.update (Function.update v₁ (a 3) (v₁ (a 2))) (a 4) 0
  let v₃ := Function.update (Function.update v₂ (a 0) (subM (v₂ (a 0)) (v₂ (a 3)))) (a 3) 0
  let v₄ := Function.update v₃ (a 0) (OracleProgram.truthValue (v₃ (a 0) = 0))
  have h₁ := Runs.copy hI (a 1) (a 0) (a 4)
    (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide)) v
  have h₂ := Runs.copy hI (a 2) (a 3) (a 4)
    (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide)) v₁
  have h₃ := Runs.subtractCounter hI (a 0) (a 3) (a.injective.ne (by decide)) v₂
  have h₄ := Runs.zeroTest hI (a 0) v₃
  refine ⟨v₄, h₁.seq hI (h₂.seq hI (h₃.seq hI h₄)), ?_, ?_, ?_, ?_⟩
  · simp [v₄, v₃, v₂, v₁, a.injective.eq_iff, sub_zero_iff]
  · simp [v₄, v₃, a.injective.eq_iff]
  · simp [v₄, v₃, v₂, a.injective.eq_iff]
  · intro i hi0 hi3 hi4
    simp [v₄, v₃, v₂, v₁, hi0, hi3, hi4]

theorem Runs.equal (hI : ModelsOracleISigma 1 M Z) (a : Fin 5 ↪ Fin r)
    (v : Fin r → M) : ∃ w : Fin r → M,
      Runs Z (equal a) v w ∧
      w (a 0) = OracleProgram.truthValue (v (a 1) = v (a 2)) ∧
      w (a 3) = 0 ∧ w (a 4) = 0 ∧
      ∀ i, i ≠ a 0 → i ≠ a 3 → i ≠ a 4 → w i = v i := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨w, hw, hout, h3, h4, hframe⟩ := Runs.lessEqual hI a v
  have hin1 : w (a 1) = v (a 1) := hframe _
    (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide))
  have hin2 : w (a 2) = v (a 2) := hframe _
    (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide))
  by_cases hle : v (a 1) ≤ v (a 2)
  · have hwpos : w (a 0) ≠ 0 := by rw [hout]; simp [OracleProgram.truthValue, hle]
    obtain ⟨z, hz, hzout, hz3, hz4, hzframe⟩ := Runs.lessEqual hI (swapInputs a) w
    have hbranch := Runs.branchZero_nonzero hI (a 0) hwpos hz (A := skip)
    refine ⟨z, hw.seq hI hbranch, ?_, by simpa using hz3, by simpa using hz4, ?_⟩
    · have he : v (a 2) ≤ v (a 1) ↔ v (a 1) = v (a 2) :=
        ⟨fun h ↦ le_antisymm hle h, fun h ↦ h ▸ le_rfl⟩
      simpa only [swapInputs_zero, swapInputs_one, swapInputs_two, hin1, hin2, he] using hzout
    · intro i hi0 hi3 hi4
      exact (hzframe i (by simpa using hi0) (by simpa using hi3)
        (by simpa using hi4)).trans (hframe i hi0 hi3 hi4)
  · have hwzero : w (a 0) = 0 := by simpa [OracleProgram.truthValue, hle] using hout
    have he : v (a 1) ≠ v (a 2) := fun h ↦ hle (le_of_eq h)
    have hbranch := Runs.branchZero_zero hI (a 0) hwzero (runs_skip hI0 Z w)
      (B := Routine.lessEqual (swapInputs a))
    refine ⟨w, hw.seq hI hbranch, ?_, h3, h4, hframe⟩
    simp [hwzero, OracleProgram.truthValue, he]

end Pigeonhole_Principle.OracleCounter.Routine
