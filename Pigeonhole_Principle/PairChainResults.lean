module

public import Pigeonhole_Principle.PairSchedule

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace ArithmeticChain

variable {n : ℕ} {A : Type u} (C : ArithmeticChain.{u} (n + 1))

theorem pairTask_map_transition_limit (i j : ℕ) (h : i ≤ j)
    (T : PairTask n A (C.Model i)) :
    (T.map (C.transition i j h)).map (C.of j) = T.map (C.of i) := by
  rw [PairTask.map_comp]
  congr 1
  funext x
  exact C.of_transition i j h x

theorem exists_pairTask_preimage (T : PairTask n A C.Limit) :
    ∃ i, ∃ S : PairTask n A (C.Model i), S.map (C.of i) = T := by
  obtain ⟨p, φ, hφ, v, k, x⟩ := T
  obtain ⟨i, w, hw⟩ := C.exists_tuple (Fin.snoc v k)
  have hv : C.of i ∘ Fin.init w = v := by
    funext a
    simpa only [Function.comp_apply, Fin.snoc_castSucc, Fin.init_def] using
      congrFun hw a.castSucc
  have hk : C.of i (w (Fin.last p)) = k := by
    simpa only [Function.comp_apply, Fin.snoc_last] using congrFun hw (Fin.last p)
  refine ⟨i, ⟨p, φ, hφ, Fin.init w, w (Fin.last p), x⟩, ?_⟩
  simp only [PairTask.map, hv, hk]

end ArithmeticChain

namespace PairSchedule

variable {n : ℕ} {A : Type u} [ExpArith A] [Countable A]
  (hn : 1 ≤ n) (hA : ModelsFirstOrderISigma n A) (δ β : A) (hβ : TowerBudget δ β)

theorem of_comp_original (t : ℕ) :
    (chain hn hA δ β hβ).of t ∘ (stage hn hA δ β hβ t).original =
      (chain hn hA δ β hβ).of 0 := by
  rw [stage_original_eq_transition]
  funext x
  exact (chain hn hA δ β hβ).of_transition 0 t (Nat.zero_le t) x

theorem of_comp_step (t : ℕ) :
    (chain hn hA δ β hβ).of (t + 1) ∘ stepMap hn hA δ β hβ t =
      (chain hn hA δ β hβ).of t := by
  have hs : (chain hn hA δ β hβ).transition t (t + 1) (Nat.le_succ t) =
      stepMap hn hA δ β hβ t := by
    erw [transition_succ hn hA δ β hβ t t le_rfl]
    funext x
    exact congrArg (stepMap hn hA δ β hβ t) ((chain hn hA δ β hβ).self t x)
  rw [← hs]
  funext x
  exact (chain hn hA δ β hβ).of_transition t (t + 1) (Nat.le_succ t) x

theorem task_handled_in_limit (i : ℕ)
    (T : PairTask n A ((chain hn hA δ β hβ).Model i)) (hx : 2 ≤ T.size) :
    (T.map ((chain hn hA δ β hβ).of i)).Handled
      (hA.mono hn) ((chain hn hA δ β hβ).of 0) β := by
  obtain ⟨b, hTb⟩ := (stage hn hA δ β hβ i).enumerates T
  let t := Nat.pair i b
  have hit : i ≤ t := Nat.left_le_pair i b
  let U := (stage hn hA δ β hβ t).tasks i b
  have hU : U = T.map ((chain hn hA δ β hβ).transition i t hit) := by
    erw [show U = (stage hn hA δ β hβ t).tasks i b from rfl,
      old_tasks_transition hn hA δ β hβ i t hit b, hTb]
    rfl
  have hxU : 2 ≤ U.size := by simpa only [hU, PairTask.map] using hx
  have hx' : 2 ≤ (stage hn hA δ β hβ t).original U.size := by
    have he : IsSigmaElementary (n + 1) (stage hn hA δ β hβ t).original :=
      (stage hn hA δ β hβ t).elementary
    simpa only [IsSigmaElementary.map_two he] using
      (IsSigmaElementary.le_iff he 2 U.size).mp hxU
  have hhandled : (U.map (stepMap hn hA δ β hβ t)).Handled (hA.mono hn)
      (stepMap hn hA δ β hβ t ∘ (stage hn hA δ β hβ t).original) β := by
    have hs := extension_handled hn hA δ β hβ (stage hn hA δ β hβ t)
    simp only [t, Nat.unpair_pair] at hs
    exact hs hx'
  have hlast := (U.map (stepMap hn hA δ β hβ t)).handled_map (hA.mono hn)
    ((chain hn hA δ β hβ).of_elementary (t + 1))
    (stage_induction hn hA δ β hβ (t + 1)) (limit_induction hn hA δ β hβ) β hhandled
  change (U.map (stepMap hn hA δ β hβ t)).map ((chain hn hA δ β hβ).of (t + 1))
    |>.Handled (hA.mono hn)
      (((chain hn hA δ β hβ).of (t + 1) ∘ stepMap hn hA δ β hβ t) ∘
        (stage hn hA δ β hβ t).original) β at hlast
  erw [PairTask.map_comp, of_comp_step, of_comp_original] at hlast
  have hUL : U.map ((chain hn hA δ β hβ).of t) =
      T.map ((chain hn hA δ β hβ).of i) := by
    rw [hU]
    exact (chain hn hA δ β hβ).pairTask_map_transition_limit i t hit T
  exact hUL ▸ hlast

theorem every_pairTask_handled (T : PairTask n A (chain hn hA δ β hβ).Limit)
    (hx : 2 ≤ T.size) : T.Handled (hA.mono hn) ((chain hn hA δ β hβ).of 0) β := by
  obtain ⟨i, S, rfl⟩ := (chain hn hA δ β hβ).exists_pairTask_preimage T
  exact task_handled_in_limit hn hA δ β hβ i S hx

end PairSchedule

end Pigeonhole_Principle
