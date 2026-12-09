module

public import Pigeonhole_Principle.FullArithmeticDefinability

@[expose] public section

namespace Pigeonhole_Principle.FirstOrderDefinable

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem uniformBound {R : (Fin 2 → M) → Prop} (hR : FirstOrderDefinable R)
    (hPA : ModelsFirstOrderPA M) (a : M) (htotal : ∀ x < a, ∃ y : M, R ![x, y]) :
    ∃ B : M, ∀ x < a, ∃ y < B, R ![x, y] := by
  have hr : FirstOrderDefinable (fun v : Fin 4 → M ↦ R ![v 2, v 3]) :=
    (hR.reindex ![2, 3]).congr (fun _ ↦ iff_of_eq (congrArg R (by ext j; fin_cases j <;> rfl)))
  have hy : FirstOrderDefinable (fun v : Fin 4 → M ↦ v 3 < v 1) :=
    .of_delta0 ((Delta0Function.var 3).lt (.var 1))
  have hx : FirstOrderDefinable (fun v : Fin 3 → M ↦ v 2 < v 0) :=
    .of_delta0 ((Delta0Function.var 2).lt (.var 0))
  have hP : FirstOrderDefinable (fun v : Fin 1 → M ↦
      ∃ B : M, ∀ x < v 0, ∃ y < B, R ![x, y]) :=
    ((hx.imp (hy.and hr).ex).all).ex.congr (fun _ ↦ Iff.rfl)
  have hle : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ≤ a) :=
    .of_delta0 ((Delta0Function.var 0).le (.const a))
  have hguard := (hle.imp hP).induction hPA
  apply hguard ?_ ?_ a le_rfl
  · intro _
    exact ⟨0, fun x hx ↦ (not_lt_of_ge zero_le hx).elim⟩
  · intro x ih hxa
    obtain ⟨B, hB⟩ := ih (le_trans le_self_add hxa)
    obtain ⟨y, hy⟩ := htotal x (lt_of_lt_of_le (ExpArith.lt_add_one x) hxa)
    refine ⟨B + y + 1, fun z hz ↦ ?_⟩
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hz) with hzx | rfl
    · obtain ⟨w, hw, hRw⟩ := hB z hzx
      exact ⟨w, lt_of_lt_of_le hw (le_trans le_self_add le_self_add), hRw⟩
    · exact ⟨y, lt_of_le_of_lt le_add_self (ExpArith.lt_add_one (B + y)), hy⟩

theorem regularity {R : (Fin 2 → M) → Prop} (hR : FirstOrderDefinable R)
    (hPA : ModelsFirstOrderPA M) (a : M)
    (hunbounded : ∀ z : M, ∃ x > z, ∃ y < a, R ![x, y]) :
    ∃ y < a, ∀ z : M, ∃ x > z, R ![x, y] := by
  classical
  by_contra hn
  have hbounded : ∀ y < a, ∃ B : M, ∀ x : M, B < x → ¬ R ![x, y] := by
    intro y hy
    have hny : ¬ ∀ z : M, ∃ x > z, R ![x, y] := fun h ↦ hn ⟨y, hy, h⟩
    push Not at hny
    exact hny
  have hr : FirstOrderDefinable (fun v : Fin 3 → M ↦ R ![v 2, v 0]) :=
    (hR.reindex ![2, 0]).congr (fun _ ↦ iff_of_eq (congrArg R (by ext j; fin_cases j <;> rfl)))
  have hlt : FirstOrderDefinable (fun v : Fin 3 → M ↦ v 1 < v 2) :=
    .of_delta0 ((Delta0Function.var 1).lt (.var 2))
  have hb : FirstOrderDefinable (fun v : Fin 2 → M ↦
      ∀ x : M, v 1 < x → ¬ R ![x, v 0]) :=
    (hlt.imp hr.not).all.congr (fun _ ↦ Iff.rfl)
  obtain ⟨B, hB⟩ := hb.uniformBound hPA a hbounded
  obtain ⟨x, hx, y, hy, hRxy⟩ := hunbounded B
  obtain ⟨b, hb, hbx⟩ := hB y hy
  exact hbx x (lt_trans hb hx) hRxy

theorem exists_least {P : (Fin 1 → M) → Prop} (hP : FirstOrderDefinable P)
    (hPA : ModelsFirstOrderPA M) (hex : ∃ x : M, P ![x]) :
    ∃ x : M, P ![x] ∧ ∀ y < x, ¬ P ![y] := by
  classical
  by_contra hn
  have hsmaller : ∀ x : M, P ![x] → ∃ y < x, P ![y] := by
    intro x hx
    by_contra h
    apply hn
    exact ⟨x, hx, fun y hy hPy ↦ h ⟨y, hy, hPy⟩⟩
  have hlt : FirstOrderDefinable (fun v : Fin 2 → M ↦ v 1 < v 0) :=
    .of_delta0 ((Delta0Function.var 1).lt (.var 0))
  have hp : FirstOrderDefinable (fun v : Fin 2 → M ↦ P ![v 1]) :=
    (hP.reindex ![1]).congr (fun _ ↦ iff_of_eq (congrArg P (by ext j; fin_cases j; rfl)))
  have hinit : FirstOrderDefinable (fun v : Fin 1 → M ↦ ∀ y < v 0, ¬ P ![y]) :=
    (hlt.imp hp.not).all.congr (fun _ ↦ Iff.rfl)
  have hnone : ∀ x : M, ∀ y < x, ¬ P ![y] := hinit.induction hPA
    (fun y hy ↦ (not_lt_of_ge zero_le hy).elim) (by
      intro x ih y hy hPy
      rcases lt_or_eq_of_le (lt_add_one_iff.mp hy) with hyx | rfl
      · exact ih y hyx hPy
      · obtain ⟨z, hz, hPz⟩ := hsmaller _ hPy
        exact ih z hz hPz)
  obtain ⟨x, hx⟩ := hex
  exact hnone (x + 1) x (ExpArith.lt_add_one x) hx

end Pigeonhole_Principle.FirstOrderDefinable
