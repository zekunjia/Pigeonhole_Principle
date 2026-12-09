module

public import Pigeonhole_Principle.PreservationSchedule

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace ArithmeticChain

variable {n : ℕ} (C : ArithmeticChain.{u} (n + 2))

theorem task_map_transition_limit (i j : ℕ) (h : i ≤ j)
    (T : InjectionTask n (C.Model i)) :
    (T.map (C.elementary i j h)).map (C.of_elementary j) = T.map (C.of_elementary i) := by
  erw [T.map_comp]
  apply T.map_congr
  funext x
  exact C.of_transition i j h x

theorem exists_task_preimage (T : InjectionTask n C.Limit) :
    ∃ i, ∃ S : InjectionTask n (C.Model i), S.map (C.of_elementary i) = T := by
  obtain ⟨p, φ, hφ, v, b, hb⟩ := T
  obtain ⟨i, w, hw⟩ := C.exists_tuple (Fin.snoc v b)
  have hv : C.of i ∘ Fin.init w = v := by
    funext a
    simpa only [Function.comp_apply, Fin.snoc_castSucc, Fin.init_def] using
      congrFun hw a.castSucc
  have hb' : C.of i (w (Fin.last p)) = b := by
    simpa only [Function.comp_apply, Fin.snoc_last] using congrFun hw (Fin.last p)
  have hp : 0 < w (Fin.last p) := by
    apply (C.of_lt_of i 0 _).mp
    erw [C.of_zero, hb']
    exact hb
  refine ⟨i, ⟨p, φ, hφ, Fin.init w, w (Fin.last p), hp⟩, ?_⟩
  simp only [InjectionTask.map, hv, hb']

end ArithmeticChain

namespace PreservationSchedule

variable {n : ℕ} {M : Type u} [ExpArith M] [Countable M]
  {cuts : Set (Set M)} (hstep : PreservingStepExists.{u} n)
  (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I)
  (hM : ModelsFirstOrderISigma (n + 1) M)

theorem transition_succ (i j : ℕ) (hij : i ≤ j) :
    (chain hstep hcount hcuts hM).transition i (j + 1) (Nat.le_succ_of_le hij) =
      (stepMap hstep hcount hcuts hM) j ∘ (chain hstep hcount hcuts hM).transition i j hij :=
  ArithmeticChain.sequenceTransition_succ _ _ i j hij

theorem stage_original_eq_transition (t : ℕ) :
    ((stage hstep hcount hcuts hM) t).original = (chain hstep hcount hcuts hM).transition 0 t (Nat.zero_le t) := by
  induction t with
  | zero =>
    funext x
    exact ((chain hstep hcount hcuts hM).self 0 x).symm
  | succ t ih =>
    change (stepMap hstep hcount hcuts hM) t ∘ ((stage hstep hcount hcuts hM) t).original = (chain hstep hcount hcuts hM).transition 0 (t + 1) _
    erw [transition_succ hstep hcount hcuts hM 0 t (Nat.zero_le t), ih]
    rfl

theorem transition_cofinal (i j : ℕ) (hij : i ≤ j) : IsCofinalMap ((chain hstep hcount hcuts hM).transition i j hij) :=
  ArithmeticChain.sequenceTransition_cofinal _ _ (step_elementary hstep hcount hcuts hM)
    (fun t ↦ (extension hstep hcount hcuts ((stage hstep hcount hcuts hM) t)).cofinal) i j hij

theorem stage_induction (t : ℕ) : ModelsFirstOrderISigma (n + 1) ((chain hstep hcount hcuts hM).Model t) :=
  ((stage hstep hcount hcuts hM) t).induction

theorem transition_concentrated (i j : ℕ) (hij : i ≤ j)
    (S : WitnessSystem (n + 1) ((chain hstep hcount hcuts hM).Model i)) (hS : S.RowConcentrated) :
    (S.map ((chain hstep hcount hcuts hM).elementary i j hij)).RowConcentrated :=
  ArithmeticChain.sequenceTransition_concentrated _ _ (step_elementary hstep hcount hcuts hM)
    (fun t T hT ↦ (extension hstep hcount hcuts ((stage hstep hcount hcuts hM) t)).concentrated T hT) i j hij S hS

theorem limit_concentrated (i : ℕ) (S : WitnessSystem (n + 1) ((chain hstep hcount hcuts hM).Model i))
    (hS : S.RowConcentrated) : (S.map ((chain hstep hcount hcuts hM).of_elementary i)).RowConcentrated :=
  (chain hstep hcount hcuts hM).rowConcentrated_limit (stage_induction hstep hcount hcuts hM) i S
    (fun j hij ↦ transition_concentrated hstep hcount hcuts hM i j hij S hS)

theorem transition_unfilled (I : Set M) (hI : I ∈ cuts) (t : ℕ) :
    LeavesCutUnfilled ((chain hstep hcount hcuts hM).transition 0 t (Nat.zero_le t)) I := by
  erw [← stage_original_eq_transition]
  exact ((stage hstep hcount hcuts hM) t).unfilled I hI

theorem limit_unfilled (I : Set M) (hI : I ∈ cuts) : LeavesCutUnfilled ((chain hstep hcount hcuts hM).of 0) I :=
  (chain hstep hcount hcuts hM).leavesCutUnfilled_limit I (transition_unfilled hstep hcount hcuts hM I hI)

theorem old_tasks_next (t a b : ℕ) (ha : a ≤ t) :
    ((stage hstep hcount hcuts hM) (t + 1)).tasks a b =
      (((stage hstep hcount hcuts hM) t).tasks a b).map (step_elementary hstep hcount hcuts hM t) := by
  change (if a ≤ t then _ else _) = _
  simp only [ha, ↓reduceIte]
  rfl

theorem old_tasks_transition (i j : ℕ) (hij : i ≤ j) (b : ℕ) :
    ((stage hstep hcount hcuts hM) j).tasks i b = (((stage hstep hcount hcuts hM) i).tasks i b).map ((chain hstep hcount hcuts hM).elementary i j hij) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hself : (chain hstep hcount hcuts hM).transition i i le_rfl = id := funext ((chain hstep hcount hcuts hM).self i)
    erw [InjectionTask.map_congr _ _ (IsSigmaElementary.refl (n + 2)) hself,
      InjectionTask.map_id]
  | succ j hij ih =>
    erw [old_tasks_next hstep hcount hcuts hM j i b hij, ih, InjectionTask.map_comp]
    apply InjectionTask.map_congr
    exact (transition_succ hstep hcount hcuts hM i j hij).symm

theorem scheduled_task_killed (t : ℕ)
    (hinj : (((stage hstep hcount hcuts hM) t).tasks (Nat.unpair t).1 (Nat.unpair t).2).IsInjection) :
    ((((stage hstep hcount hcuts hM) t).tasks (Nat.unpair t).1 (Nat.unpair t).2).map
      (step_elementary hstep hcount hcuts hM t)).Killed :=
  (extension hstep hcount hcuts ((stage hstep hcount hcuts hM) t)).killed hinj

theorem no_injectionTask_in_limit (i : ℕ) (T : InjectionTask n ((chain hstep hcount hcuts hM).Model i)) :
    ¬ (T.map ((chain hstep hcount hcuts hM).of_elementary i)).IsInjection := by
  intro hinj
  obtain ⟨b, hTb⟩ := ((stage hstep hcount hcuts hM) i).enumerates T
  let t := Nat.pair i b
  have hit : i ≤ t := Nat.left_le_pair i b
  let U := ((stage hstep hcount hcuts hM) t).tasks i b
  have hU : U = T.map ((chain hstep hcount hcuts hM).elementary i t hit) := by
    erw [show U = ((stage hstep hcount hcuts hM) t).tasks i b from rfl,
      old_tasks_transition hstep hcount hcuts hM i t hit b, hTb]
    rfl
  have hUL : U.map ((chain hstep hcount hcuts hM).of_elementary t) = T.map ((chain hstep hcount hcuts hM).of_elementary i) := by
    erw [hU, (chain hstep hcount hcuts hM).task_map_transition_limit]
  have hUi : U.IsInjection := U.injection_of_map ((chain hstep hcount hcuts hM).of_elementary t) (hUL.symm ▸ hinj)
  have hkilled : (U.map (step_elementary hstep hcount hcuts hM t)).Killed := by
    have hs := scheduled_task_killed hstep hcount hcuts hM t
    simp only [t, Nat.unpair_pair] at hs
    exact hs hUi
  have hlast := (U.map (step_elementary hstep hcount hcuts hM t)).killed_map
    ((chain hstep hcount hcuts hM).of_elementary (t + 1)) hkilled
  have hnext : (chain hstep hcount hcuts hM).transition t (t + 1) (Nat.le_succ t) = (stepMap hstep hcount hcuts hM) t := by
    erw [transition_succ hstep hcount hcuts hM t t le_rfl]
    funext x
    exact congrArg (stepMap hstep hcount hcuts hM t) ((chain hstep hcount hcuts hM).self t x)
  have hmapped : U.map (step_elementary hstep hcount hcuts hM t) =
      U.map ((chain hstep hcount hcuts hM).elementary t (t + 1) (Nat.le_succ t)) :=
    U.map_congr _ _ hnext.symm
  erw [hmapped, (chain hstep hcount hcuts hM).task_map_transition_limit, hUL] at hlast
  exact (T.map ((chain hstep hcount hcuts hM).of_elementary i)).killed_not_injection hlast hinj

theorem limit_modelsWPHP : ModelsWPHP (n + 2) (chain hstep hcount hcuts hM).Limit := by
  have hK : ModelsFirstOrderISigma (n + 1) (chain hstep hcount hcuts hM).Limit :=
    (chain hstep hcount hcuts hM).limit_modelsISigma (Nat.le_succ (n + 1)) (stage_induction hstep hcount hcuts hM)
  have hK0 : ModelsISigma 0 (chain hstep hcount hcuts hM).Limit ∅ := (modelsFirstOrderISigma_iff 0 (chain hstep hcount hcuts hM).Limit).mp hK.zero
  apply (modelsWPHP_iff_no_injectionTask hK0).mpr
  intro T
  obtain ⟨i, S, rfl⟩ := (chain hstep hcount hcuts hM).exists_task_preimage T
  exact no_injectionTask_in_limit hstep hcount hcuts hM i S

end PreservationSchedule

end Pigeonhole_Principle
