module

public import Pigeonhole_Principle.OracleCounterRoutineLoops

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {r : ℕ}

@[reducible] def clear (i : Fin r) : Routine r := «while» i skip

@[reducible] def move (src dst : Fin r) : Routine r := «while» src (inc dst)

@[reducible] def moveAddTwo (src dst tmp : Fin r) : Routine r :=
  «while» src ((inc dst).seq (inc tmp))

@[reducible] def add (src dst tmp : Fin r) : Routine r :=
  (clear tmp).seq ((moveAddTwo src dst tmp).seq (move tmp src))

@[reducible] def copy (src dst tmp : Fin r) : Routine r := (clear dst).seq (add src dst tmp)

variable {M : Type*} [ExpArith M] {Z : Set M}

private theorem sub_const_definable (hI0 : ModelsISigma 0 M ∅) (x : M) :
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

theorem Runs.clear (hI : ModelsOracleISigma 1 M Z) (i : Fin r) (v : Fin r → M) :
    Runs Z (clear i) v (Function.update v i 0) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let F : M → Fin r → M := fun j ↦ Function.update v i (subM (v i) j)
  have hF : ∀ k, Delta0Function (fun w : Fin 1 → M ↦ F (w 0) k) := by
    intro k
    by_cases hk : k = i
    · subst k
      simpa only [F, Function.update_self] using sub_const_definable hI0 (v i)
    · simpa only [F, Function.update_of_ne hk] using
        (Delta0Function.const (v k) : Delta0Function (fun _ : Fin 1 → M ↦ v k))
  have hh := runs_while_of_trajectory hI i skip F hF (v i)
    (fun j _ ↦ by simp [F]) (by
      intro j hj
      have he : Function.update (F j) i (subM (F j i) 1) = F (j + 1) := by
        simp only [F, Function.update_self, Function.update_idem, sub_sub_one hj]
      rw [he]
      exact runs_skip hI0 Z _)
  simpa [F, clear] using hh

theorem Runs.move (hI : ModelsOracleISigma 1 M Z) (src dst : Fin r) (hne : src ≠ dst)
    (v : Fin r → M) :
    Runs Z (move src dst) v
      (Function.update (Function.update v src 0) dst (v dst + v src)) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let F : M → Fin r → M := fun j ↦
    Function.update (Function.update v src (subM (v src) j)) dst (v dst + j)
  have hF : ∀ k, Delta0Function (fun w : Fin 1 → M ↦ F (w 0) k) := by
    intro k
    by_cases hkd : k = dst
    · subst k
      simpa only [F, Function.update_self] using
        ((Delta0Function.const (v dst)).add (.var 0) :
          Delta0Function (fun w : Fin 1 → M ↦ v dst + w 0))
    · by_cases hks : k = src
      · subst k
        simpa only [F, Function.update_of_ne hne, Function.update_self] using
          sub_const_definable hI0 (v src)
      · simpa only [F, Function.update_of_ne hkd, Function.update_of_ne hks] using
          (Delta0Function.const (v k) : Delta0Function (fun _ : Fin 1 → M ↦ v k))
  have hh := runs_while_of_trajectory hI src (inc dst) F hF (v src)
    (fun j _ ↦ by simp [F, hne]) (by
      intro j hj
      let u := Function.update (F j) src (subM (F j src) 1)
      have he : Function.update u dst (u dst + 1) = F (j + 1) := by
        funext k
        by_cases hkd : k = dst
        · subst k
          simp [u, F, Ne.symm hne, add_assoc]
        · by_cases hks : k = src
          · subst k
            simp [u, F, hne, sub_sub_one hj]
          · simp [u, F, hkd, hks]
      have hh := runs_inc hI0 Z dst u
      rw [he] at hh
      exact hh)
  simpa [F, move] using hh

theorem Runs.moveAddTwo (hI : ModelsOracleISigma 1 M Z) (src dst tmp : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (v : Fin r → M) :
    Runs Z (moveAddTwo src dst tmp) v
      (Function.update (Function.update (Function.update v src 0) dst (v dst + v src))
        tmp (v tmp + v src)) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let F : M → Fin r → M := fun j ↦
    Function.update (Function.update (Function.update v src (subM (v src) j))
      dst (v dst + j)) tmp (v tmp + j)
  have hF : ∀ k, Delta0Function (fun w : Fin 1 → M ↦ F (w 0) k) := by
    intro k
    by_cases hkt : k = tmp
    · subst k
      simpa only [F, Function.update_self] using
        ((Delta0Function.const (v tmp)).add (.var 0) :
          Delta0Function (fun w : Fin 1 → M ↦ v tmp + w 0))
    · by_cases hkd : k = dst
      · subst k
        simpa only [F, Function.update_of_ne hdt, Function.update_self] using
          ((Delta0Function.const (v dst)).add (.var 0) :
            Delta0Function (fun w : Fin 1 → M ↦ v dst + w 0))
      · by_cases hks : k = src
        · subst k
          simpa only [F, Function.update_of_ne hst, Function.update_of_ne hsd,
            Function.update_self] using sub_const_definable hI0 (v src)
        · simpa only [F, Function.update_of_ne hkt, Function.update_of_ne hkd,
            Function.update_of_ne hks] using
            (Delta0Function.const (v k) : Delta0Function (fun _ : Fin 1 → M ↦ v k))
  have hh := runs_while_of_trajectory hI src ((inc dst).seq (inc tmp)) F hF (v src)
    (fun j _ ↦ by simp [F, hsd, hst]) (by
      intro j hj
      let u := Function.update (F j) src (subM (F j src) 1)
      let u' := Function.update u dst (u dst + 1)
      have he : Function.update u' tmp (u' tmp + 1) = F (j + 1) := by
        funext k
        by_cases hkt : k = tmp
        · subst k
          simp [u', u, F, Ne.symm hst, Ne.symm hdt, add_assoc]
        · by_cases hkd : k = dst
          · subst k
            simp [u', u, F, Ne.symm hsd, hdt, add_assoc]
          · by_cases hks : k = src
            · subst k
              simp [u', u, F, hsd, hst, sub_sub_one hj]
            · simp [u', u, F, hkt, hkd, hks]
      have hh := (runs_inc hI0 Z dst u).seq hI (runs_inc hI0 Z tmp u')
      rw [he] at hh
      exact hh)
  simpa [F, moveAddTwo] using hh

theorem Runs.add (hI : ModelsOracleISigma 1 M Z) (src dst tmp : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (v : Fin r → M) :
    Runs Z (add src dst tmp) v
      (Function.update (Function.update v dst (v dst + v src)) tmp 0) := by
  classical
  let v₁ := Function.update v tmp 0
  let v₂ := Function.update (Function.update (Function.update v₁ src 0)
    dst (v₁ dst + v₁ src)) tmp (v₁ tmp + v₁ src)
  let v₃ := Function.update (Function.update v₂ tmp 0) src (v₂ src + v₂ tmp)
  have h₁ := Runs.clear hI tmp v
  have h₂ := Runs.moveAddTwo hI src dst tmp hsd hst hdt v₁
  have h₃ := Runs.move hI tmp src (Ne.symm hst) v₂
  have he : v₃ = Function.update (Function.update v dst (v dst + v src)) tmp 0 := by
    funext k
    by_cases hks : k = src
    · subst k
      simp [v₁, v₂, v₃, hsd, hst, hdt]
    · by_cases hkt : k = tmp
      · subst k
        simp [v₁, v₂, v₃, Ne.symm hst]
      · by_cases hkd : k = dst
        · subst k
          simp [v₁, v₂, v₃, hst, hdt, Ne.symm hsd]
        · simp [v₁, v₂, v₃, hks, hkt, hkd]
  have hh : Runs Z (Routine.add src dst tmp) v v₃ := h₁.seq hI (h₂.seq hI h₃)
  rwa [he] at hh

theorem Runs.copy (hI : ModelsOracleISigma 1 M Z) (src dst tmp : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (v : Fin r → M) :
    Runs Z (copy src dst tmp) v
      (Function.update (Function.update v dst (v src)) tmp 0) := by
  classical
  have hh := (Runs.clear hI dst v).seq hI
    (Runs.add hI src dst tmp hsd hst hdt (Function.update v dst 0))
  simpa only [copy, Function.update_self, Function.update_of_ne hsd, zero_add,
    Function.update_idem] using hh

end Pigeonhole_Principle.OracleCounter.Routine
