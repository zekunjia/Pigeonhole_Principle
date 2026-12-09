module

public import Pigeonhole_Principle.ElementaryEmbeddings
public import Pigeonhole_Principle.WitnessSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

namespace IsSigmaElementary

theorem bit_eq_one_iff {k : ℕ} {e : M → N} (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (A x : M) :
    bitM A x = 1 ↔ bitM (e A) (e x) = 1 := by
  constructor
  · intro h
    rw [← he.map_bit hM0 hN0, h, he.map_one]
  · intro h
    apply he.injective
    rw [he.map_bit hM0 hN0, h, he.map_one]

end IsSigmaElementary

namespace WitnessSystem

variable {n k : ℕ} {e : M → N}

def map (S : WitnessSystem n M) (he : IsSigmaElementary k e) : WitnessSystem n N where
  parameters := S.parameters
  formula := S.formula
  isPi := S.isPi
  values := e ∘ S.values
  bound := e S.bound
  code := e S.code
  code_lt := by
    rw [← he.map_exp2]
    exact (he.lt_iff _ _).mp S.code_lt

@[simp] theorem map_bound (S : WitnessSystem n M) (he : IsSigmaElementary k e) :
    (S.map he).bound = e S.bound := rfl

@[simp] theorem map_code (S : WitnessSystem n M) (he : IsSigmaElementary k e) :
    (S.map he).code = e S.code := rfl

@[simp] theorem map_values (S : WitnessSystem n M) (he : IsSigmaElementary k e) :
    (S.map he).values = e ∘ S.values := rfl

theorem rel_map_iff (S : WitnessSystem n M) (he : IsSigmaElementary k e)
    (hnk : n ≤ k) (x z : M) : S.Rel x z ↔ (S.map he).Rel (e x) (e z) := by
  have h := he.pi_of_le hnk S.isPi (Fin.snoc (Fin.snoc S.values x) z)
  simpa only [Rel, map, Fin.comp_snoc] using h

theorem mem_map_iff (S : WitnessSystem n M) (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (x : M) :
    S.Mem x ↔ (S.map he).Mem (e x) :=
  and_congr (he.lt_iff x S.bound) (he.bit_eq_one_iff hM0 hN0 S.code x)

end WitnessSystem

end Pigeonhole_Principle
