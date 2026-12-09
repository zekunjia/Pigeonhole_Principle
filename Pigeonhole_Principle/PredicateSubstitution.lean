module

public import Pigeonhole_Principle.RandomPaths
public import Pigeonhole_Principle.SecondOrderRandomnessTheory

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
universe u

def insertPred {n l k : ℕ} (P : Fin l → L2Formula (n+1) k) :
    {m r : ℕ} → L2Formula m l → (Fin n → Fin r) → (Fin m → Fin r) → L2Formula r k
  | _,_,.falsum,_,_ => .falsum
  | _,_,.eq s t,_,f => .eq (s.rename f) (t.rename f)
  | _,_,.le s t,_,f => .le (s.rename f) (t.rename f)
  | _,_,.mem i t,g,f => (P i).substVars (Fin.snoc (fun j ↦ L2Term.var (g j)) (t.rename f))
  | _,_,.imp φ ψ,g,f => .imp (insertPred P φ g f) (insertPred P ψ g f)
  | _,r,.all φ,g,f => .all (insertPred P φ (Fin.castSucc ∘ g) (Fin.snoc (Fin.castSucc ∘ f) (Fin.last r)))

theorem holds_insertPred {M : Type u} [ExpArith M] {n l k m r : ℕ}
    (P : Fin l → L2Formula (n+1) k) (φ : L2Formula m l)
    (g : Fin n → Fin r) (f : Fin m → Fin r) (v : Fin r → M) (S : Fin k → Set M) :
    (insertPred P φ g f).Holds v S ↔ φ.Holds (v ∘ f)
      (fun i ↦ {x | (P i).Holds (Fin.snoc (v ∘ g) x) S}) := by
  induction φ generalizing r with
  | falsum => rfl
  | eq s t => simp [insertPred,L2Term.eval_rename]
  | le s t => simp [insertPred,L2Term.eval_rename]
  | mem i t =>
    simp only [insertPred,L2Formula.holds_substVars,L2Formula.holds_mem,Set.mem_ofPred_eq]
    apply iff_of_eq
    apply congrArg (fun a ↦ (P i).Holds a S)
    ext j
    cases j using Fin.lastCases <;> simp [L2Term.eval_rename]
  | imp φ ψ h₁ h₂ => exact imp_congr (h₁ ..) (h₂ ..)
  | all φ ih =>
    simp only [insertPred,L2Formula.holds_all]
    apply forall_congr'; intro x
    rw [ih]
    have one : Fin.snoc v x ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last r) = Fin.snoc (v ∘ f) x := by
      ext j; cases j using Fin.lastCases <;> simp
    have two : Fin.snoc v x ∘ (Fin.castSucc ∘ g) = v ∘ g := by ext j; simp
    rw [one,two]

end Pigeonhole_Principle.HalfMeasureTrees
