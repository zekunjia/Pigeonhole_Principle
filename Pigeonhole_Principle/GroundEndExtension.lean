module

public import Pigeonhole_Principle.GroundTermModel
public import Pigeonhole_Principle.InitialArithmetic
public import Pigeonhole_Principle.SignedJumpDiagram
public import Pigeonhole_Principle.UniversalSequenceNonstandardBounds
public import Pigeonhole_Principle.FirstOrderDefinableFunctions

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith FirstOrderProof

universe u
variable {M : Type u} [ExpArith M]

structure NumeralDiagram (X : Set M) : Prop where
  add (x y : M) : atom 0 (lit (x+y)) (app 0 (lit x) (lit y)) ∈ X
  mul (x y : M) : atom 0 (lit (x*y)) (app 1 (lit x) (lit y)) ∈ X
  exp (x : M) : atom 0 (lit (exp2 x)) (app 2 (lit x) (lit 0)) ∈ X
  le (x y : M) : x ≤ y ↔ atom 1 (lit x) (lit y) ∈ X

namespace Coherent

variable {X : Set M} {w : Counter M} (D : Coherent X w)

noncomputable def numeral (x : M) : D.Model := D.ofTerm (lit x)

theorem initial (a : D.raw.Laws) (hPA : ModelsFirstOrderPA M) (num : NumeralDiagram X)
    (hx : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X)) :
    letI := a.expArith
    ∀ x (y : D.Model), y ≤ D.numeral x → ∃ t, D.numeral t = y := by
  let _ := a.expArith
  apply initial_of_definable_numeral_cuts hPA D.numeral (by rfl)
    (fun x ↦ (D.ofTerm_eq_iff ..).mpr (num.add x 1))
  intro y
  induction y using Quotient.inductionOn with
  | _ q =>
    have f : Delta0Function (fun v : Fin 1 → M ↦ atom 1 (lit (v 0)) q) :=
      .pair hPA.isSigma0 (.const 1) (.pair hPA.isSigma0 ((Delta0Function.pair hPA.isSigma0 (.const 0) (.var 0)).add (.const 1)) (.const q))
    apply (hx.comp ![fun v : Fin 1 → M ↦ atom 1 (lit (v 0)) q] (by
      intro i; fin_cases i; exact .of_delta0 f)).not.congr
    intro v
    exact (not_le (a := D.numeral (v 0)) (b := D.ofTerm q))

theorem bounded_elementary (a : D.raw.Laws) (hPA : ModelsFirstOrderPA M) (num : NumeralDiagram X)
    (hx : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X)) :
    letI := a.expArith
    IsSigmaElementary 0 D.numeral := by
  let _ := a.expArith
  apply sigma_zero_of_initial_arithmetic D.numeral rfl rfl
    (fun x y ↦ (D.ofTerm_eq_iff ..).mpr (num.add x y))
    (fun x y ↦ (D.ofTerm_eq_iff ..).mpr (num.mul x y))
    (fun x ↦ (D.ofTerm_eq_iff ..).mpr (num.exp x)) num.le
  exact D.initial a hPA num hx

theorem sigma_elementary (a : D.raw.Laws) (hPA : ModelsFirstOrderPA M)
    (targetPA : @ModelsFirstOrderPA D.Model a.expArith) (num : NumeralDiagram X)
    (hx : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X))
    (signed : ∀ q : M, FOHolds signedJumpFormula.{u} ![q] ↔ sat X w signedJumpFormula.{u} ![lit q]) :
    letI := a.expArith
    IsSigmaElementary 1 D.numeral := by
  let _ := a.expArith
  apply (sigmaElementary_iff_signedJump (hPA.isSigma 1) (targetPA.isSigma 1)
    (D.bounded_elementary a hPA num hx)).mpr
  intro q
  have hv : D.ofTerm ∘ ![lit q] = ![D.numeral q] := by ext i; fin_cases i; rfl
  exact (signed q).trans (hv ▸ (D.formula_truth a signedJumpFormula ![lit q]).symm)

include D in

theorem exists_end_extension_of_ground_assignment (hPA : ModelsFirstOrderPA M)
    (hx : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X)) (num : NumeralDiagram X)
    (axioms : ∀ a : ArithmeticAxiom, sat X w (arithmeticAxiomSentence a) Fin.elim0)
    (pred : Counter M)
    (failStep : ∀ {m : ℕ} (φ : FOFormula (m+1)) (v : Fin m → M) (t : M),
      sat X w φ (Fin.snoc v (lit 0)) → ¬ sat X w φ (Fin.snoc v t) →
      sat X w φ (Fin.snoc v (pred φ v)) ∧ ¬ sat X w φ (Fin.snoc v (app 0 (pred φ v) (lit 1))))
    (signed : ∀ q : M, FOHolds signedJumpFormula.{u} ![q] ↔ sat X w signedJumpFormula.{u} ![lit q])
    {n : ℕ} (φ : FOFormula n) (v : Fin n → M) (desired : sat X w φ (lit ∘ v)) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (e : M → N), ModelsFirstOrderPA N ∧ IsSigmaElementary 1 e ∧
        (∀ a b, b ≤ e a → ∃ c, e c = b) ∧ FOHolds φ (e ∘ v) := by
  let a := D.arithmetic axioms
  let _ := a.expArith
  have hN : ModelsFirstOrderPA D.Model := D.pa_of_predecessor a pred failStep
  exact ⟨D.Model,a.expArith,D.numeral,hN,D.sigma_elementary a hPA hN num hx signed,
    D.initial a hPA num hx,(D.formula_truth a φ (lit ∘ v)).mpr desired⟩

end Coherent
end Pigeonhole_Principle.UniversalSequence.Ground
