module

public import Pigeonhole_Principle.RamseyArityLifting

@[expose] public section

namespace Pigeonhole_Principle

abbrev ModelsFRTStandardColors (r k n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ModelsFRTFixedColors r n M (k : M)

theorem ModelsFRT.fixedStandardColors {r k n : ℕ} {M : Type*} [ExpArith M]
    (h : ModelsFRT r n M) (hk : 0 < k) : ModelsFRTStandardColors r k n M := by
  intro p θ hθ a
  have hkM : (0 : M) < (k : M) := by
    simpa only [Nat.cast_zero] using (ExpArith.natCast_strictMono (M := M)) hk
  exact h θ hθ (k : M) hkM a

end Pigeonhole_Principle
