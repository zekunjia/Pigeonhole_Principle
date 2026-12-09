module

public import Pigeonhole_Principle.CodedUltrapowerTowers
public import Pigeonhole_Principle.CountableRefinementUltrafilter

@[expose] public section

namespace Pigeonhole_Principle.CodedUltrapower.CoherentTower

universe u v

variable {M : Type u} [ExpArith M] {ι : Type v}

def ofGlobal (B : ℕ → M) (P : ∀ t, IndexProjection (B t) (B (t + 1)))
    (π : ∀ t, ι → {i : M // i < B t})
    (hπ : ∀ t x, (P t).index (π (t + 1) x) = π t x)
    (U : Ultrafilter ι) : CoherentTower M where
  bound := B
  projection := P
  ultrafilter := fun t ↦ U.map (π t)
  compatible := by
    intro t
    change (U.map (π (t + 1))).map (P t).index = U.map (π t)
    rw [Ultrafilter.map_map]
    exact congrArg (fun f ↦ U.map f) (funext (hπ t))

theorem ofGlobal_mem_iff (B : ℕ → M) (P : ∀ t, IndexProjection (B t) (B (t + 1)))
    (π : ∀ t, ι → {i : M // i < B t})
    (hπ : ∀ t x, (P t).index (π (t + 1) x) = π t x)
    (U : Ultrafilter ι) (t : ℕ) (X : Set {i : M // i < B t}) :
    X ∈ (ofGlobal B P π hπ U).ultrafilter t ↔ π t ⁻¹' X ∈ U := Iff.rfl

end Pigeonhole_Principle.CodedUltrapower.CoherentTower
