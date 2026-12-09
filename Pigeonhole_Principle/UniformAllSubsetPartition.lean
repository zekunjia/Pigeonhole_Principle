module

public import Pigeonhole_Principle.UniformInjectionSystems
public import Pigeonhole_Principle.AllSubsetPartitionWidth
public import Pigeonhole_Principle.AllSubsetPartitionConcentration

@[expose] public section

namespace Pigeonhole_Principle.UniformAllSubset

open ExpArith

universe u

noncomputable def formula {n p : ℕ} (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma (n + 1)) : FOFormula (p + 4) :=
  AllSubsetPartition.formula.{u} (UniformInjection.formula.{u} θ hθ)
    (UniformInjection.formula_isPi θ hθ)

theorem formula_isPi {n p : ℕ} (θ : FOFormula (p + 2))
    (hθ : θ.IsSigma (n + 1)) : (formula.{u} θ hθ).IsPi n :=
  AllSubsetPartition.formula_isPi _ _

variable {n p : ℕ} {M : Type u} [ExpArith M]

noncomputable def partition (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (s m : M) (hs : 2 ≤ s) :
    PartitionSystem n M :=
  AllSubsetPartition.partition (UniformInjection.system θ hθ hI0 v (exp2 s) m) hI0 s hs

theorem partition_formula (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (s m : M) (hs : 2 ≤ s) :
    (partition θ hθ hI0 v s m hs).system.formula = formula.{u} θ hθ := rfl

theorem partition_values (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (s m : M) (hs : 2 ≤ s) :
    (partition θ hθ hI0 v s m hs).system.values = Fin.snoc (Fin.snoc v m) s := rfl

theorem total (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (s m : M) (hs : 2 ≤ s)
    (hF : FormulaInjection θ v (exp2 s) m) : (partition θ hθ hI0 v s m hs).Total :=
  AllSubsetPartition.system_total _ hI0 s (UniformInjection.system_mem_iff θ hθ hI0 v _ m)
    (UniformInjection.system_total θ hθ hI0 v _ m hF)

theorem width_atMost (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (v : Fin p → M) (s m : M) (hs : 2 ≤ s)
    (hF : FormulaInjection θ v (exp2 s) m) :
    (partition θ hθ hI0 v s m hs).WidthAtMost (exp2 m) :=
  AllSubsetPartition.width_atMost _ hI hI0 s m hs rfl
    (UniformInjection.system_mem_iff θ hθ hI0 v _ m)
    (fun _ _ hD ↦ UniformInjection.stage_card_le θ hθ hI hI0 v _ m hF hD)

theorem halfConcentrated (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (v : Fin p → M) (s m : M) (hs : 2 ≤ s)
    (hF : FormulaInjection θ v (exp2 s) m) :
    (partition θ hθ hI0 v s m hs).system.HalfConcentrated :=
  AllSubsetPartition.halfConcentrated _ hI hI0 s
    (UniformInjection.system_mem_iff θ hθ hI0 v _ m)
    (UniformInjection.system_total θ hθ hI0 v _ m hF)

theorem star_resolved (θ : FOFormula (p + 2)) (hθ : θ.IsSigma (n + 1))
    (hI0 : ModelsISigma 0 M ∅) (v : Fin p → M) (s m : M) (hs : 2 ≤ s)
    (hF : FormulaInjection θ v (exp2 s) m) {x : M} (hx : x < s) :
    ∃ B : M, ∀ y < s, y ≠ x → ∃ z < B,
      (partition θ hθ hI0 v s m hs).system.Rel (unorderedPair x y) z :=
  AllSubsetPartition.star_resolved _ hI0 s
    (UniformInjection.system_mem_iff θ hθ hI0 v _ m)
    (UniformInjection.system_total θ hθ hI0 v _ m hF) hx

end Pigeonhole_Principle.UniformAllSubset
