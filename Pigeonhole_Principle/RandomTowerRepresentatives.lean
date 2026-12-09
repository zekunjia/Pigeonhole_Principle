module

public import Pigeonhole_Principle.CompatibleCylinderTower
public import Pigeonhole_Principle.RandomMatchedInputs
public import Pigeonhole_Principle.RandomPackageInjectionTransfer

@[expose] public section

namespace Pigeonhole_Principle.CodedUltrapower.CoherentTower

open ExpArith RandomBlock Randomness

universe u

variable {M : Type u} [ExpArith M]

def projectNumber (T : CoherentTower M) {t k : ℕ} (h : t ≤ k) : M → M :=
  Nat.leRecOn h (fun {s} f ↦ f ∘ (T.projection s).value) id

theorem projectNumber_definable (T : CoherentTower M) {t k : ℕ} (h : t ≤ k) :
    Delta0Function (fun v : Fin 1 → M ↦ T.projectNumber h (v 0)) := by
  induction h with
  | refl => simpa only [projectNumber, Nat.leRecOn_self, id_eq] using (Delta0Function.var (M := M) (0 : Fin 1))
  | step h ih =>
    simpa only [projectNumber, Nat.leRecOn_succ h, Function.comp_apply, Matrix.cons_val_zero] using
      (T.projection _).compose_definable ih

theorem down_value (T : CoherentTower M) {t k : ℕ} (h : t ≤ k)
    (i : {x : M // x < T.bound k}) :
    (InverseThreads.down (I := fun s ↦ {x : M // x < T.bound s}) (fun s ↦ (T.projection s).index) h i).val = T.projectNumber h i.val := by
  induction h with
  | refl => simp only [InverseThreads.down,projectNumber,Nat.leRecOn_self,id_eq]
  | step h ih =>
    simpa only [InverseThreads.down,projectNumber,Nat.leRecOn_succ h, Function.comp_apply, IndexProjection.index] using
      ih ((T.projection _).index i)

theorem composed {f g : M → M}
    (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hg : Delta0Function (fun v : Fin 1 → M ↦ g (v 0))) :
    Delta0Function (fun v : Fin 1 → M ↦ f (g (v 0))) := by
  exact hf.comp ![fun v : Fin 1 → M ↦ g (v 0)] (by intro i; fin_cases i; exact hg)

theorem transition_succ_apply (T : CoherentTower M) (hI0 : ModelsISigma 0 M ∅)
    (hM : ModelsFirstOrderISigma 1 M) {t k : ℕ} (h : t ≤ k) (x : T.Stage hI0 t) :
    (T.chain hI0 hM).transition t (k+1) (Nat.le.step h) x =
      T.step hI0 hM k ((T.chain hI0 hM).transition t k h x) :=
  ((T.chain hI0 hM).comp t k (k+1) h (Nat.le_succ k) x).symm.trans
    (congrFun (T.transition_next hI0 hM k) _)

theorem transition_rep (T : CoherentTower M) (hI0 : ModelsISigma 0 M ∅)
    (hM : ModelsFirstOrderISigma 1 M) {t k : ℕ} (h : t ≤ k)
    {f : M → M} (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0))) :
    (T.chain hI0 hM).transition t k h (ofDefinable (T.bound t) (T.ultrafilter t) hI0 hf) =
      ofDefinable (T.bound k) (T.ultrafilter k) hI0 (composed hf (T.projectNumber_definable h)) := by
  induction h with
  | refl =>
    refine ((T.chain hI0 hM).self t _).trans ?_
    apply (ofDefinable_eq_iff _ _ hI0 _ _).mpr
    exact Filter.Eventually.of_forall (fun i ↦ by simp only [projectNumber, Nat.leRecOn_self, id_eq, Matrix.cons_val_zero])
  | @step k h ih =>
    rw [T.transition_succ_apply hI0 hM h, ih]
    rw [T.step_row]
    apply (ofDefinable_eq_iff _ _ hI0 _ _).mpr
    exact Filter.Eventually.of_forall (fun i ↦ by simp [projectNumber,Nat.leRecOn_succ h])

theorem transition_coordinate (T : CoherentTower M) (hI0 : ModelsISigma 0 M ∅)
    (hM : ModelsFirstOrderISigma 1 M) (start : ℕ) (g : ℕ → M → M)
    (hg : ∀ s, Delta0Function (fun v : Fin 1 → M ↦ g s (v 0)))
    (hgstep : ∀ s, start ≤ s → ∀ i : {x : M // x < T.bound (s+1)},
      g (s+1) i.val = g s ((T.projection s).index i).val) {t k : ℕ}
    (ht : start ≤ t) (h : t ≤ k) :
    (T.chain hI0 hM).transition t k h (ofDefinable (T.bound t) (T.ultrafilter t) hI0 (hg t)) =
      ofDefinable (T.bound k) (T.ultrafilter k) hI0 (hg k) := by
  induction h with
  | refl => exact (T.chain hI0 hM).self _ _
  | @step k h ih =>
    rw [T.transition_succ_apply hI0 hM h, ih, T.step_row]
    exact (ofDefinable_eq_iff _ _ _ _ _).mpr
      (Filter.Eventually.of_forall (fun i ↦ (hgstep k (ht.trans h) i).symm))

end Pigeonhole_Principle.CodedUltrapower.CoherentTower
