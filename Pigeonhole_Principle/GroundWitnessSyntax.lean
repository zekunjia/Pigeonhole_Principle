module

public import Pigeonhole_Principle.GroundSyntax

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

variable {M : Type*} [ExpArith M]

noncomputable def packedArgs : {m : ℕ} → (Fin m → M) → M
  | 0, _ => lit 0
  | _+1, v => app 3 (v 0) (packedArgs (Fin.tail v))

noncomputable def canonicalCounter (key : {m : ℕ} → FOFormula (m+1) → ℕ)
    {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) : M :=
  app ((4+2*key ψ : ℕ) : M) (packedArgs v) (lit 0)

noncomputable def inductionPredecessor (key : {m : ℕ} → FOFormula (m+1) → ℕ)
    {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) : M :=
  app ((4+2*key ψ+1 : ℕ) : M) (packedArgs v) (lit 0)

end Pigeonhole_Principle.UniversalSequence.Ground
