module

public import Pigeonhole_Principle.OrdinaryArithmeticTranslation
public import Pigeonhole_Principle.OrdinaryArithmeticExpansion
public import Pigeonhole_Principle.Hierarchy

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FFL.FirstOrder

attribute [local instance] reduct

variable {M : Type*} [ExpArith M]

theorem exponential_original (hI0 : ModelsFirstOrderISigma 0 M) (x : M) :
    letI := reduct_modelsISigma hI0
    Arithmetic.Exponential x (ExpArith.exp2 x) := by
  let _ := reduct_modelsISigma hI0
  have hb : ℬ[<, ℒₒᵣ].Closure Arithmetic.exponentialDef.val :=
    Bounding.Hierarchy.zero_iff_bounded.mp Arithmetic.exponentialDef.sigma_prop
  obtain ⟨ψ, hψ, heψ⟩ := exists_bounded_translation hb
    (q := 1) (fun e : Empty ↦ e.elim) ![.var 0, .exp2 (.var 0)]
  have he : ∀ z : M, FOHolds ψ (Fin.snoc Fin.elim0 z) ↔
      Arithmetic.Exponential z (ExpArith.exp2 z) := by
    intro z
    have hz := heψ M (Fin.snoc Fin.elim0 z)
    have hbv : (fun i ↦ (![L2Term.var 0, .exp2 (.var 0)] i).eval
        (Fin.snoc Fin.elim0 z)) = ![z, ExpArith.exp2 z] := by
      funext i
      exact Fin.cases (by simp [Fin.snoc])
        (fun i ↦ Fin.cases (by simp [Fin.snoc]) (fun i ↦ i.elim0) i) i
    rw [hbv] at hz
    have hfv : (fun e : Empty ↦ ((fun a : Empty ↦ a.elim) e : L2Term 1).eval
        (Fin.snoc Fin.elim0 z)) = Empty.elim := by
      funext e
      exact e.elim
    rw [hfv] at hz
    exact hz.trans (by simp)
  apply (he x).mp
  apply hI0 ψ hψ Fin.elim0
  · apply (he 0).mpr
    rw [ExpArith.exp2_zero]
    exact Arithmetic.Exponential.exponential_zero_one
  · intro z hz
    apply (he (z + 1)).mpr
    have hs := (he z).mp hz |>.succ
    simpa only [ExpArith.exp2_succ, two_mul] using hs

@[instance_reducible] noncomputable def reexpanded (hI1 : ModelsFirstOrderISigma 1 M) : ExpArith M :=
  @expansion M (reduct M) (reduct_modelsISigma hI1)

theorem reexpanded_exp2 (hI1 : ModelsFirstOrderISigma 1 M) (x : M) :
    @ExpArith.exp2 M (reexpanded hI1) x = ExpArith.exp2 x := by
  let _ := reduct_modelsISigma hI1
  change Exp.exp x = ExpArith.exp2 x
  apply Arithmetic.exp_of_exponential
  exact exponential_original (hI1.mono (Nat.zero_le 1)) x

theorem reexpanded_le_iff (hI1 : ModelsFirstOrderISigma 1 M) (x y : M) :
    @LE.le M (reexpanded hI1).toLE x y ↔ x ≤ y := by
  change (x = y ∨ x < y) ↔ x ≤ y
  exact le_iff_eq_or_lt.symm

theorem eval_reexpanded (hI1 : ModelsFirstOrderISigma 1 M) {m : ℕ}
    (t : L2Term m) (v : Fin m → M) :
    @L2Term.eval M (reexpanded hI1) m t v = t.eval v := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add s t ihs iht =>
    change @L2Term.eval M (reexpanded hI1) m s v +
      @L2Term.eval M (reexpanded hI1) m t v = s.eval v + t.eval v
    rw [ihs, iht]
  | mul s t ihs iht =>
    change @L2Term.eval M (reexpanded hI1) m s v *
      @L2Term.eval M (reexpanded hI1) m t v = s.eval v * t.eval v
    rw [ihs, iht]
  | exp2 t ih =>
    change @ExpArith.exp2 M (reexpanded hI1) (@L2Term.eval M (reexpanded hI1) m t v) =
      ExpArith.exp2 (t.eval v)
    rw [reexpanded_exp2, ih]

theorem holds_reexpanded_iff (hI1 : ModelsFirstOrderISigma 1 M) {m k : ℕ}
    (φ : L2Formula m k) (v : Fin m → M) (S : Fin k → Set M) :
    @L2Formula.Holds M (reexpanded hI1) m k φ v S ↔ φ.Holds v S := by
  induction φ with
  | falsum => rfl
  | eq s t => simp only [L2Formula.Holds, eval_reexpanded]
  | le s t =>
    change @LE.le M (reexpanded hI1).toLE
      (@L2Term.eval M (reexpanded hI1) _ s v) (@L2Term.eval M (reexpanded hI1) _ t v) ↔
      s.eval v ≤ t.eval v
    rw [reexpanded_le_iff, eval_reexpanded, eval_reexpanded]
  | mem j t => simp only [L2Formula.Holds, eval_reexpanded]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v S) (ihψ v S)
  | all φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc v x) S

theorem foHolds_reexpanded_iff (hI1 : ModelsFirstOrderISigma 1 M) {m : ℕ}
    (φ : FOFormula m) (v : Fin m → M) :
    @FOHolds M (reexpanded hI1) m φ v ↔ FOHolds φ v :=
  holds_reexpanded_iff hI1 φ v _

end Pigeonhole_Principle.OrdinaryArithmetic
