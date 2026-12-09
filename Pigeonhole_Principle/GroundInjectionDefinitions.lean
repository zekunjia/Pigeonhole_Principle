module

public import Pigeonhole_Principle.WitnessRanks
public import Pigeonhole_Principle.UnpairDefinability

@[expose] public section

namespace Pigeonhole_Principle.GroundInjection

open ExpArith

variable {M : Type*} [ExpArith M]

def Eval (θ : FOFormula 3) (d e x : M) : Prop :=
  FOHolds θ ![d, e, x]

def EvaluationFunctional (θ : FOFormula 3) (d : M) : Prop :=
  ∀ e x x', Eval θ d e x → Eval θ d e x' → x = x'

def EvaluationCovers (θ : FOFormula 3) (d : M) : Prop :=
  ∀ x, ∃ e < d, Eval θ d e x

def StandardEvaluationCovers (θ : FOFormula 3) (d : M) : Prop :=
  ∀ x, ∃ e : ℕ, Eval θ d (e : M) x

theorem StandardEvaluationCovers.bounded
    {θ : FOFormula 3} {d : M} (h : StandardEvaluationCovers θ d)
    (hd : ∀ e : ℕ, (e : M) < d) : EvaluationCovers θ d := by
  intro x
  obtain ⟨e, he⟩ := h x
  exact ⟨(e : M), hd e, he⟩

def Candidate (χ : FOFormula 3) (d x q : M) : Prop :=
  FOHolds χ ![d, x, q]

def LeastCodeGraph (χ : FOFormula 3) (d x y : M) : Prop :=
  ∃ q, IsLeastRelWitness (Candidate χ d) x q ∧ mUnpair1 q = y

def IsInjectionInto (G : M → M → Prop) (d : M) : Prop :=
  (∀ x, ∃ y, G x y) ∧
  (∀ x y, G x y → y < d) ∧
  (∀ x y y', G x y → G x y' → y = y') ∧
  (∀ x x' y, G x y → G x' y → x = x')

theorem pi_candidate {n : ℕ} {χ : FOFormula 3} (hχ : χ.IsPi n) (d : M) :
    PiDefinable n (fun v : Fin 2 → M ↦ Candidate χ d (v 0) (v 1)) := by
  refine (PiDefinable.of_formula_params (p := 1) (q := 2) χ hχ ![d]).congr ?_
  intro v
  have hv : Fin.append ![d] v = ![d, v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  rfl

theorem leastCodeGraph_total {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {χ : FOFormula 3} (hχ : χ.IsPi n) {d : M}
    (hcover : ∀ x, ∃ q, Candidate χ d x q) :
    ∀ x, ∃ y, LeastCodeGraph χ d x y := by
  intro x
  obtain ⟨q, hq⟩ := exists_leastRelWitness hI (pi_candidate hχ d) x (hcover x)
  exact ⟨mUnpair1 q, q, hq, rfl⟩

theorem leastCodeGraph_unique {χ : FOFormula 3} {d x y y' : M}
    (hy : LeastCodeGraph χ d x y) (hy' : LeastCodeGraph χ d x y') : y = y' := by
  obtain ⟨q, hq, hqy⟩ := hy
  obtain ⟨q', hq', hqy'⟩ := hy'
  have heq := hq.unique hq'
  rw [← hqy, ← hqy', heq]

theorem leastCodeGraph_sound {χ θ : FOFormula 3} {d : M}
    (hsound : ∀ x q, Candidate χ d x q →
      mUnpair1 q < d ∧ Eval θ d (mUnpair1 q) x)
    {x y : M} (h : LeastCodeGraph χ d x y) :
    y < d ∧ Eval θ d y x := by
  obtain ⟨q, hq, rfl⟩ := h
  exact hsound x q hq.1

theorem leastCodeGraph_injective {χ θ : FOFormula 3} {d : M}
    (hsound : ∀ x q, Candidate χ d x q →
      mUnpair1 q < d ∧ Eval θ d (mUnpair1 q) x)
    (hfun : EvaluationFunctional θ d) {x x' y : M}
    (hx : LeastCodeGraph χ d x y) (hx' : LeastCodeGraph χ d x' y) : x = x' :=
  hfun y x x' (leastCodeGraph_sound hsound hx).2 (leastCodeGraph_sound hsound hx').2

theorem leastCodeGraph_isInjectionInto {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) {χ θ : FOFormula 3} (hχ : χ.IsPi n)
    {d : M} (hcover : ∀ x, ∃ q, Candidate χ d x q)
    (hsound : ∀ x q, Candidate χ d x q →
      mUnpair1 q < d ∧ Eval θ d (mUnpair1 q) x)
    (hfun : EvaluationFunctional θ d) :
    IsInjectionInto (LeastCodeGraph χ d) d :=
  ⟨leastCodeGraph_total hI hχ hcover,
    fun _ _ h ↦ (leastCodeGraph_sound hsound h).1,
    fun _ _ _ h h' ↦ leastCodeGraph_unique h h',
    fun _ _ _ h h' ↦ leastCodeGraph_injective hsound hfun h h'⟩

end Pigeonhole_Principle.GroundInjection
