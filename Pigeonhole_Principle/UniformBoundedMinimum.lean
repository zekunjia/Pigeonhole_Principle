module

public import Pigeonhole_Principle.UniformBoundedTabulation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem UniformBoundedPredicate.definable {M : Type u} [ExpArith M]
    {r : ℕ} (P : UniformBoundedPredicate.{u} r) (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (P.eval (M := M)) := by
  refine (Delta0Definable.of_formula P.formula P.delta0).congr fun v ↦ ?_
  exact (P.formula.holds_congr (fun _ ↦ rfl) (fun i ↦ i.elim0)).trans (P.holds_iff hI0 v)

namespace UniformBoundedFunction

theorem exists_minimum {r : ℕ} (P : UniformBoundedPredicate.{u} (r + 1))
    (B : UniformBoundedFunction.{u} r) :
    ∃ F : UniformBoundedFunction.{u} r,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
        F.eval v ≤ B.eval v ∧
        (F.eval v < B.eval v → P.eval (Fin.snoc v (F.eval v))) ∧
        ∀ x < F.eval v, ¬ P.eval (Fin.snoc v x) := by
  let ι : Fin r → UniformBoundedFunction.{u} (r + 1) := fun i ↦ .var i.castSucc
  let ρ : Fin (r + 1) → UniformBoundedFunction.{u} (r + 2) :=
    Fin.snoc (fun i ↦ .var i.castSucc.castSucc) (.var (Fin.last (r + 1)))
  let G : UniformBoundedPredicate.{u} (r + 1) :=
    (UniformBoundedPredicate.le (.var (Fin.last r)) (B.comp ι)).and
      (((UniformBoundedPredicate.lt (.var (Fin.last r)) (B.comp ι)).imp P).and
        ((P.comp ρ).not.allBound (.var (Fin.last r))))
  have hG {M : Type u} [ExpArith M] (v : Fin r → M) (y : M) :
      G.eval (Fin.snoc v y) ↔
        y ≤ B.eval v ∧ (y < B.eval v → P.eval (Fin.snoc v y)) ∧
        ∀ x < y, ¬ P.eval (Fin.snoc v x) := by
    have hι : (fun i ↦ (ι i).eval (Fin.snoc v y)) = v := by
      ext i
      simp [ι]
    have hρ (x : M) : (fun i ↦ (ρ i).eval (Fin.snoc (Fin.snoc v y) x)) = Fin.snoc v x := by
      ext i
      cases i using Fin.lastCases <;> simp [ρ]
    simp only [G, UniformBoundedPredicate.eval_and, UniformBoundedPredicate.eval_le,
      UniformBoundedPredicate.eval_lt, UniformBoundedPredicate.eval_imp,
      UniformBoundedPredicate.eval_allBound, UniformBoundedPredicate.eval_not,
      UniformBoundedPredicate.eval_comp, eval_var, Fin.snoc_last, eval_comp, hι, hρ]
  have he : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin r → M),
      ∃! y, y < B.bound.eval v ∧ G.eval (Fin.snoc v y) := by
    intro M _ hI0 v
    have hp : Delta0Definable (fun w : Fin 1 → M ↦ P.eval (Fin.snoc v (w 0))) := by
      let fs : Fin (r + 1) → (Fin 1 → M) → M :=
        Fin.snoc (fun i (_w : Fin 1 → M) ↦ v i) (fun w ↦ w 0)
      have hh := (P.definable hI0).comp fs (by
          intro i
          cases i using Fin.lastCases <;> simp only [fs, Fin.snoc_last, Fin.snoc_castSucc]
          · exact .var 0
          · exact .const _)
      exact hh.congr fun w ↦ by
        have hv : (fun i ↦ fs i w) = Fin.snoc v (w 0) := by
          ext i
          cases i using Fin.lastCases <;> simp [fs]
        rw [hv]
    have hex : ∃ y, G.eval (Fin.snoc v y) := by
      by_cases h : ∃ x < B.eval v, P.eval (Fin.snoc v x)
      · obtain ⟨x, hx, hpx⟩ := h
        obtain ⟨y, hpy, hmin⟩ := hp.exists_least hI0 ⟨x, hpx⟩
        have hyx : y ≤ x := by
          by_contra hn
          exact hmin x (lt_of_not_ge hn) hpx
        exact ⟨y, (hG v y).mpr ⟨(hyx.trans_lt hx).le, fun _ ↦ hpy, hmin⟩⟩
      · exact ⟨B.eval v, (hG v _).mpr ⟨le_rfl, fun hx ↦ (lt_irrefl _ hx).elim,
          fun x hx hp ↦ h ⟨x, hx, hp⟩⟩⟩
    obtain ⟨y, hy⟩ := hex
    obtain ⟨hyb, hyp, hymin⟩ := (hG v y).mp hy
    refine ⟨y, ⟨lt_of_le_of_lt hyb (B.lt_bound hI0 v), hy⟩, ?_⟩
    intro z hz
    obtain ⟨hzb, hzp, hzmin⟩ := (hG v z).mp hz.2
    apply le_antisymm
    · by_contra hn
      have hyz : y < z := lt_of_not_ge hn
      exact hzmin y hyz (hyp (hyz.trans_le hzb))
    · by_contra hn
      have hzy : z < y := lt_of_not_ge hn
      exact hymin z hzy (hzp (hzy.trans_le hyb))
  refine ⟨of_unique G B.bound he, fun {M} _ hI0 v ↦ ?_⟩
  exact (hG v _).mp (of_unique_spec G B.bound he hI0 v)

end UniformBoundedFunction

end Pigeonhole_Principle
