module

public import Pigeonhole_Principle.ErdosRadoRamsey
public import Pigeonhole_Principle.DefinableColoring

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem finiteRamsey_erdosRado_bound {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) :
    ModelsFRTBound r n M (erdosRadoBound r) := by
  intro a k hk p θ hθ v hcolor
  have hI0 : ModelsISigma 0 M ∅ :=
    (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨F, hF, hFbound, hagree⟩ :=
    exists_delta0_coloring hn hI θ hθ v (erdosRadoBound r a k) k hk hcolor
  obtain ⟨i, hi, c, hc⟩ := coded_ramsey_erdosRado hI0 hr F hF a k hk hFbound
  exact ⟨c, i, hi, hc.to_formula hagree⟩

theorem finiteRamsey_erdosRado_sequence_bound {r n p : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma n)
    (a k : M) (hk : 0 < k) (v : Fin p → M)
    (hcolor : FormulaColoring θ v (erdosRadoBound r a k) k) :
    ∃ c : M, ∃ i < k,
      FormulaHomogeneousSequence θ v a (erdosRadoBound r a k) c i :=
  finiteRamsey_erdosRado_bound hr hn hI a k hk θ hθ v hcolor

theorem finiteRamsey_erdosRado {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma n M) : ModelsFRT r n M :=
  (finiteRamsey_erdosRado_bound hr hn hI).toScheme

end Pigeonhole_Principle
