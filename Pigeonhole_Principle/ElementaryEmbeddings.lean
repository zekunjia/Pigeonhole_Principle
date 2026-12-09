module

public import Pigeonhole_Principle.Hierarchy
public import Pigeonhole_Principle.Definability

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]

def IsSigmaElementary (k : ℕ) (e : M → N) : Prop :=
  ∀ {m : ℕ} (φ : FOFormula m), φ.IsSigma k → ∀ v : Fin m → M,
    FOHolds φ v ↔ FOHolds φ (e ∘ v)

namespace IsSigmaElementary

variable {k l : ℕ} {e : M → N}

theorem sigma (he : IsSigmaElementary k e) {m : ℕ} {φ : FOFormula m}
    (hφ : φ.IsSigma k) (v : Fin m → M) :
    FOHolds φ v ↔ FOHolds φ (e ∘ v) :=
  he φ hφ v

theorem mono (he : IsSigmaElementary k e) (hlk : l ≤ k) :
    IsSigmaElementary l e :=
  fun φ hφ v ↦ he φ (isSigma_mono hlk hφ) v

theorem pi (he : IsSigmaElementary k e) {m : ℕ} {φ : FOFormula m}
    (hφ : φ.IsPi k) (v : Fin m → M) :
    FOHolds φ v ↔ FOHolds φ (e ∘ v) := by
  obtain ⟨ψ, hψ, hneg⟩ := L2Formula.exists_isSigma_iff_not_of_isPi hφ
  have h := he ψ hψ v
  change ψ.Holds v (emptySetAssignment M) ↔
    ψ.Holds (e ∘ v) (emptySetAssignment N) at h
  rw [hneg M v (emptySetAssignment M), hneg N (e ∘ v) (emptySetAssignment N)] at h
  exact not_iff_not.mp h

theorem sigma_of_le (he : IsSigmaElementary k e) (hlk : l ≤ k)
    {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma l) (v : Fin m → M) :
    FOHolds φ v ↔ FOHolds φ (e ∘ v) :=
  sigma (he.mono hlk) hφ v

theorem pi_of_le (he : IsSigmaElementary k e) (hlk : l ≤ k)
    {m : ℕ} {φ : FOFormula m} (hφ : φ.IsPi l) (v : Fin m → M) :
    FOHolds φ v ↔ FOHolds φ (e ∘ v) :=
  pi (he.mono hlk) hφ v

theorem delta0 (he : IsSigmaElementary k e) {m : ℕ} {φ : FOFormula m}
    (hφ : φ.IsSigma0) (v : Fin m → M) :
    FOHolds φ v ↔ FOHolds φ (e ∘ v) :=
  he φ (.of_isSigma0 hφ) v

theorem injective (he : IsSigmaElementary k e) : Function.Injective e := by
  intro x y hxy
  exact (he.delta0 (L2Formula.IsSigma0.eq (.var (0 : Fin 2)) (.var 1)) ![x, y]).mpr hxy

theorem map_zero (he : IsSigmaElementary k e) : e 0 = 0 :=
  (he.delta0 (L2Formula.IsSigma0.eq (.var (0 : Fin 1)) .zero) ![0]).mp rfl

theorem map_one (he : IsSigmaElementary k e) : e 1 = 1 :=
  (he.delta0 (L2Formula.IsSigma0.eq (.var (0 : Fin 1)) .one) ![1]).mp rfl

theorem map_add (he : IsSigmaElementary k e) (x y : M) :
    e (x + y) = e x + e y :=
  (he.delta0 (L2Formula.IsSigma0.eq (.var (2 : Fin 3)) (.add (.var 0) (.var 1)))
    ![x, y, x + y]).mp rfl

theorem map_mul (he : IsSigmaElementary k e) (x y : M) :
    e (x * y) = e x * e y :=
  (he.delta0 (L2Formula.IsSigma0.eq (.var (2 : Fin 3)) (.mul (.var 0) (.var 1)))
    ![x, y, x * y]).mp rfl

theorem map_exp2 (he : IsSigmaElementary k e) (x : M) :
    e (ExpArith.exp2 x) = ExpArith.exp2 (e x) :=
  (he.delta0 (L2Formula.IsSigma0.eq (.var (1 : Fin 2)) (.exp2 (.var 0)))
    ![x, ExpArith.exp2 x]).mp rfl

theorem le_iff (he : IsSigmaElementary k e) (x y : M) :
    x ≤ y ↔ e x ≤ e y :=
  he.delta0 (L2Formula.IsSigma0.le (.var (0 : Fin 2)) (.var 1)) ![x, y]

theorem lt_iff (he : IsSigmaElementary k e) (x y : M) :
    x < y ↔ e x < e y := by
  simpa only [FOHolds, L2Formula.holds_lt, L2Term.eval_var, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    he.delta0 (L2Formula.IsSigma0.lt (.var (0 : Fin 2)) (.var 1)) ![x, y]

theorem strictMono (he : IsSigmaElementary k e) : StrictMono e :=
  fun x y hxy ↦ (he.lt_iff x y).mp hxy

theorem map_natCast (he : IsSigmaElementary k e) (a : ℕ) : e (a : M) = (a : N) := by
  induction a with
  | zero => simpa only [Nat.cast_zero] using he.map_zero
  | succ a ih => simp only [Nat.cast_add_one, he.map_add, he.map_one, ih]

theorem map_eval (he : IsSigmaElementary k e) {m : ℕ}
    (t : L2Term m) (v : Fin m → M) : e (t.eval v) = t.eval (e ∘ v) := by
  induction t with
  | var i => rfl
  | zero => exact he.map_zero
  | one => exact he.map_one
  | add s t ihs iht => simp only [L2Term.eval_add, he.map_add, ihs, iht]
  | mul s t ihs iht => simp only [L2Term.eval_mul, he.map_mul, ihs, iht]
  | exp2 t ih => simp only [L2Term.eval_exp2, he.map_exp2, ih]

theorem map_seqAt (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (K c x : M) :
    e (ExpArith.seqAt K c x) = ExpArith.seqAt (e K) (e c) (e x) := by
  let φ : FOFormula 4 := ExpArith.seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var 3)
  let v : Fin 4 → M := ![K, c, x, ExpArith.seqAt K c x]
  have hφ : φ.IsSigma0 := ExpArith.isSigma0_seqAtEqFormula _ _ _ _
  have hm : FOHolds φ v := by
    change (ExpArith.seqAtEqFormula _ _ _ _).Holds v (emptySetAssignment M)
    rw [ExpArith.holds_seqAtEqFormula_iff hM0]
    rfl
  have hn := (he.delta0 hφ v).mp hm
  change (ExpArith.seqAtEqFormula _ _ _ _).Holds (e ∘ v) (emptySetAssignment N) at hn
  rw [ExpArith.holds_seqAtEqFormula_iff hN0] at hn
  exact hn.symm

theorem map_bit (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (A x : M) :
    e (ExpArith.bitM A x) = ExpArith.bitM (e A) (e x) := by
  rw [ExpArith.bitM_eq_seqAt_one, ExpArith.bitM_eq_seqAt_one,
    he.map_seqAt hM0 hN0, he.map_one]

theorem refl (k : ℕ) : IsSigmaElementary k (id : M → M) :=
  fun _ _ _ ↦ Iff.rfl

theorem comp {f : N → P} (hf : IsSigmaElementary k f)
    (he : IsSigmaElementary k e) : IsSigmaElementary k (f ∘ e) :=
  fun φ hφ v ↦ (he φ hφ v).trans (hf φ hφ (e ∘ v))

end IsSigmaElementary

end Pigeonhole_Principle
