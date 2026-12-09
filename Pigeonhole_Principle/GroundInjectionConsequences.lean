module

public import Pigeonhole_Principle.GroundInjection
public import Pigeonhole_Principle.WitnessSystems

@[expose] public section

namespace Pigeonhole_Principle.GroundInjection

variable {M : Type*} [ExpArith M]

theorem IsInjectionInto.exists_function {G : M → M → Prop} {d : M}
    (hG : IsInjectionInto G d) :
    ∃ f : M → M, Function.Injective f ∧ (∀ x, f x < d) ∧
      ∀ x y, G x y ↔ f x = y := by
  classical
  choose f hf using hG.1
  refine ⟨f, ?_, fun x ↦ hG.2.1 x (f x) (hf x), ?_⟩
  · intro x x' heq
    apply hG.2.2.2 x x' (f x) (hf x)
    rw [heq]
    exact hf x'
  · intro x y
    exact ⟨fun h ↦ hG.2.2.1 x (f x) y (hf x) h,
      fun h ↦ h ▸ hf x⟩

theorem holds_matrix_ex (γ : FOFormula 4) (d x y : M) :
    FOHolds γ.ex ![d, x, y] ↔ MatrixGraph γ d x y := by
  unfold MatrixGraph FOHolds
  rw [L2Formula.holds_ex]
  apply exists_congr
  intro w
  have hv : Fin.snoc ![d, x, y] w = ![d, x, y, w] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]

theorem IsInjectionInto.formulaInjection {γ : FOFormula 4} {d : M}
    (hG : IsInjectionInto (MatrixGraph γ d) d) (a : M) :
    FormulaInjection γ.ex ![d] a d := by
  have hgraph (x y : M) :
      FOHolds γ.ex (Fin.snoc (Fin.snoc ![d] x) y) ↔ MatrixGraph γ d x y := by
    have hv : Fin.snoc (Fin.snoc ![d] x) y = ![d, x, y] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    exact holds_matrix_ex γ d x y
  constructor
  · intro x _hx
    obtain ⟨y, hy⟩ := hG.1 x
    exact ⟨y, hG.2.1 x y hy, (hgraph x y).mpr hy⟩
  · intro x _hx x' _hx' y _hy y' _hy' hxy hx'y'
    have hx := (hgraph x y).mp hxy
    have hx' := (hgraph x' y').mp hx'y'
    constructor
    · rintro rfl
      exact hG.2.2.1 x y y' hx hx'
    · rintro rfl
      exact hG.2.2.2 x x' y hx hx'

theorem IsInjectionInto.not_modelsWPHP {n : ℕ} {γ : FOFormula 4}
    (hγ : γ.IsPi n) {d : M} (hd : 0 < d)
    (hG : IsInjectionInto (MatrixGraph γ d) d) :
    ¬ ModelsWPHP (n + 1) M := by
  intro hW
  exact hW γ.ex (L2Formula.IsSigma.of_isPi hγ).ex ![d] d hd
    (hG.formulaInjection (2 * d))

end Pigeonhole_Principle.GroundInjection
