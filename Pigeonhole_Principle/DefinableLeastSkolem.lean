module

public import Pigeonhole_Principle.FirstOrderDefinableFunctions

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem formula_fiber_definable {q : ℕ} (φ : FOFormula (q + 1)) (v : Fin q → M) :
    FirstOrderDefinable (fun w : Fin 1 → M ↦ FOHolds φ (Fin.snoc v (w 0))) := by
  exact ((FirstOrderDefinable.of_formula φ).comp
    (Fin.snoc (fun i : Fin q ↦ fun _ : Fin 1 → M ↦ v i) (fun w ↦ w 0)) (by
      intro j
      cases j using Fin.lastCases
      · simpa only [Fin.snoc_last] using (FirstOrderFunction.var (M := M) (q := 1) 0)
      · rename_i i
        simpa only [Fin.snoc_castSucc] using (FirstOrderFunction.const (q := 1) (v i)))).congr
          (fun w ↦ φ.holds_congr (fun j ↦ by cases j using Fin.lastCases <;> simp) (fun j ↦ j.elim0))

def leastSkolem (hPA : ModelsFirstOrderPA M) {q : ℕ} (φ : FOFormula (q + 1))
    (v : Fin q → M) : M := by
  classical
  exact if h : ∃ z : M, FOHolds φ (Fin.snoc v z) then
    Classical.choose ((formula_fiber_definable φ v).exists_least hPA h)
  else 0

theorem leastSkolem_spec (hPA : ModelsFirstOrderPA M) {q : ℕ}
    (φ : FOFormula (q + 1)) (v : Fin q → M)
    (h : ∃ z : M, FOHolds φ (Fin.snoc v z)) :
    FOHolds φ (Fin.snoc v (leastSkolem hPA φ v)) ∧
      ∀ z < leastSkolem hPA φ v, ¬ FOHolds φ (Fin.snoc v z) := by
  simpa [leastSkolem, h] using
    Classical.choose_spec ((formula_fiber_definable φ v).exists_least hPA h)

theorem leastSkolem_eq_iff (hPA : ModelsFirstOrderPA M) {q : ℕ}
    (φ : FOFormula (q + 1)) (v : Fin q → M) (z : M) :
    leastSkolem hPA φ v = z ↔
      (FOHolds φ (Fin.snoc v z) ∧ ∀ y < z, ¬ FOHolds φ (Fin.snoc v y)) ∨
        (z = 0 ∧ ¬ ∃ y : M, FOHolds φ (Fin.snoc v y)) := by
  classical
  by_cases h : ∃ y : M, FOHolds φ (Fin.snoc v y)
  · have hs := leastSkolem_spec hPA φ v h
    constructor
    · intro heq
      exact Or.inl (heq ▸ hs)
    · rintro (⟨hz, hmin⟩ | ⟨_, hn⟩)
      · apply le_antisymm
        · exact le_of_not_gt (fun hlt ↦ hs.2 z hlt hz)
        · exact le_of_not_gt (fun hlt ↦ hmin _ hlt hs.1)
      · exact (hn h).elim
  · have hnone (y : M) : ¬ FOHolds φ (Fin.snoc v y) := fun hy ↦ h ⟨y, hy⟩
    simp [leastSkolem, hnone z, h, eq_comm]

theorem leastSkolem_definable (hPA : ModelsFirstOrderPA M) {q : ℕ}
    (φ : FOFormula (q + 1)) : FirstOrderFunction (leastSkolem hPA φ) := by
  have hφ : FirstOrderDefinable (fun v : Fin (q + 1) → M ↦ FOHolds φ v) :=
    .of_formula φ
  have hbody : FirstOrderDefinable (fun v : Fin (q + 2) → M ↦
      FOHolds φ (Fin.snoc (fun j : Fin q ↦ v j.castSucc.castSucc) (v (Fin.last (q + 1))))) :=
    (hφ.reindex (Fin.snoc (fun j : Fin q ↦ j.castSucc.castSucc) (Fin.last (q + 1)))).congr
      (fun v ↦ by rw [Fin.comp_snoc]; rfl)
  have hlt : FirstOrderDefinable (fun v : Fin (q + 2) → M ↦
      v (Fin.last (q + 1)) < v (Fin.last q).castSucc) :=
    .of_delta0 ((Delta0Function.var (Fin.last (q + 1))).lt (.var (Fin.last q).castSucc))
  have hmin : FirstOrderDefinable (fun v : Fin (q + 1) → M ↦
      ∀ y < v (Fin.last q), ¬ FOHolds φ (Fin.snoc (Fin.init v) y)) :=
    (hlt.imp hbody.not).all.congr (fun v ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rfl)
  have hnot : FirstOrderDefinable (fun v : Fin (q + 1) → M ↦
      ¬ ∃ y : M, FOHolds φ (Fin.snoc (Fin.init v) y)) :=
    (hφ.ex.reindex Fin.castSucc).not
  have hz : FirstOrderDefinable (fun v : Fin (q + 1) → M ↦ v (Fin.last q) = 0) :=
    .of_delta0 ((Delta0Function.var (Fin.last q)).eq (.const 0))
  exact ((hφ.and hmin).or (hz.and hnot)).congr (fun v ↦ by
    simpa only [Fin.snoc_init_self] using (leastSkolem_eq_iff hPA φ (Fin.init v) (v (Fin.last q))).symm)

end Pigeonhole_Principle
