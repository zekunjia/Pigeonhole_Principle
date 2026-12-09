module

public import Pigeonhole_Principle.ElementaryEmbeddings

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]

def IsFirstOrderElementary (e : M → N) : Prop :=
  ∀ {m : ℕ} (φ : FOFormula m) (v : Fin m → M),
    FOHolds φ v ↔ FOHolds φ (e ∘ v)

namespace IsFirstOrderElementary

theorem sigma {e : M → N} (he : IsFirstOrderElementary e) (k : ℕ) :
    IsSigmaElementary k e := fun φ _hφ v ↦ he φ v

theorem refl : IsFirstOrderElementary (id : M → M) := fun _ _ ↦ Iff.rfl

theorem comp {e : M → N} {f : N → P}
    (hf : IsFirstOrderElementary f) (he : IsFirstOrderElementary e) :
    IsFirstOrderElementary (f ∘ e) := fun φ v ↦ (he φ v).trans (hf φ (e ∘ v))

theorem injective {e : M → N} (he : IsFirstOrderElementary e) :
    Function.Injective e := IsSigmaElementary.injective (he.sigma 0)

end IsFirstOrderElementary

end Pigeonhole_Principle
