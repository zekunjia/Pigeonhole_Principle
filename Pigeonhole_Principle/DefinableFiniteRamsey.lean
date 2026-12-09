module

public import Pigeonhole_Principle.DefinableRamseyPairs
public import Pigeonhole_Principle.GeneralRamsey
public import Pigeonhole_Principle.DefinableColoring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem finiteRamsey_bound {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) :
    ModelsFRTBound r n M (ramseyBound r) := by
  intro a k hk p θ hθ v hcolor
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨F, hF, hFbound, hagree⟩ :=
    exists_delta0_coloring hn hI θ hθ v (ramseyBound r a k) k hk hcolor
  obtain ⟨i, hi, c, hc⟩ := coded_ramsey_general hI0 hr F hF a k hk hFbound
  exact ⟨c, i, hi, hc.to_formula hagree⟩

theorem finiteRamsey {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) : ModelsFRT r n M :=
  (finiteRamsey_bound hr hn hI).toScheme

theorem finiteRamsey_sequence_bound {r n p : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma n)
    (a k : M) (hk : 0 < k) (v : Fin p → M)
    (hcolor : FormulaColoring θ v (ramseyBound r a k) k) :
    ∃ c : M, ∃ i < k,
      FormulaHomogeneousSequence θ v a (ramseyBound r a k) c i :=
  finiteRamsey_bound hr hn hI a k hk θ hθ v hcolor

theorem finiteRamsey_nat {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n) :
    ModelsFRT r n ℕ :=
  finiteRamsey hr hn (modelsFirstOrderISigma_nat n)

end Pigeonhole_Principle
