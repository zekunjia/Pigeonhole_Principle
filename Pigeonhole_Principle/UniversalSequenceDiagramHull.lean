module

public import Pigeonhole_Principle.UniversalSequenceNonstandardBounds
public import Pigeonhole_Principle.FirstOrderDefinableFunctions

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

variable {M N : Type*} [ExpArith M] [ExpArith N]

theorem initial_of_definable_generated_diagram (hPA : ModelsFirstOrderPA M) (e : M → N)
    (hz : e 0 = 0) (hs : ∀ a, e (a+1) = e a+1)
    (diagram : ∀ {n : ℕ} (φ : FOFormula n),
      FirstOrderDefinable (fun v : Fin n → M ↦ FOHolds φ (e ∘ v)))
    (generated : ∀ b : N, ∃ p : ℕ, ∃ v : Fin p → M, ∃ θ : FOFormula (p+1),
      ∀ y : N, FOHolds θ (Fin.snoc (e ∘ v) y) ↔ y = b) :
    ∀ a b, b ≤ e a → ∃ x, e x = b := by
  apply initial_of_definable_numeral_cuts hPA e hz hs
  intro b
  obtain ⟨p,v,θ,hθ⟩ := generated b
  let shift : Fin (p+1) → Fin (p+1+1) :=
    Fin.lastCases (Fin.last (p+1)) (fun i : Fin p ↦ i.castSucc.castSucc)
  let lt : FOFormula (p+1+1) := .lt (.var (Fin.last (p+1))) (.var (Fin.last p).castSucc)
  let φ := ((θ.renameVars shift).and lt).ex
  let args (i : Fin (p+1)) (x : Fin 1 → M) : M := (Fin.snoc v (x 0) : Fin (p+1) → M) i
  have hargs (i : Fin (p+1)) : FirstOrderFunction (args i) := by
    cases i using Fin.lastCases with
    | last => simpa [args] using (FirstOrderFunction.var (0 : Fin 1) (M := M))
    | cast i => simpa [args] using (FirstOrderFunction.const (q := 1) (v i))
  refine ((diagram φ).comp args hargs).congr ?_
  intro x
  change FOHolds φ (e ∘ Fin.snoc v (x 0)) ↔ b < e (x 0)
  simp only [φ,FOHolds,L2Formula.holds_ex,L2Formula.holds_and,L2Formula.holds_renameVars]
  have hvec (y : N) :
      (Fin.snoc (e ∘ Fin.snoc v (x 0)) y) ∘ shift = Fin.snoc (e ∘ v) y := by
    ext i
    cases i using Fin.lastCases <;> simp [shift,Function.comp_def]
  constructor
  · rintro ⟨y,hy,hylt⟩
    rw [hvec] at hy
    have he := (hθ y).mp hy
    simpa [lt,he,L2Formula.lt,L2Formula.Holds,L2Term.eval,Function.comp_def] using hylt
  · intro hb
    refine ⟨b,?_,?_⟩
    · rw [hvec]
      exact (hθ b).mpr rfl
    · simpa [lt,L2Formula.lt,L2Formula.Holds,L2Term.eval,Function.comp_def] using hb

end Pigeonhole_Principle.UniversalSequence
