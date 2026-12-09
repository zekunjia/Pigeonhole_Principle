module

public import Pigeonhole_Principle.PresentedColoringUniqueness
public import Pigeonhole_Principle.CodedSubsetHomogeneity
public import Pigeonhole_Principle.WitnessSystemExtensions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

def otherColor {M : Type u} [ExpArith M] (i : M) : M := if i = 0 then 1 else 0

theorem otherColor_lt_two {M : Type u} [ExpArith M] (i : M) : otherColor i < 2 := by
  unfold otherColor
  split_ifs <;> first | exact one_lt_two | exact ExpArith.two_pos

theorem otherColor_ne {M : Type u} [ExpArith M] {i : M} (hi : i < 2) :
    otherColor i ≠ i := by
  rcases eq_zero_or_one_of_lt_two hi with rfl | rfl <;> simp [otherColor]

theorem otherColor_add {M : Type u} [ExpArith M] {i : M} (hi : i < 2) :
    i + otherColor i = 1 := by
  rcases eq_zero_or_one_of_lt_two hi with rfl | rfl <;> simp [otherColor]

structure PresentedColoring (n : ℕ) (M : Type u) [ExpArith M] where
  parameters : ℕ
  formula : FOFormula (parameters + 4)
  isPi : formula.IsPi n
  values : Fin parameters → M
  bound : M
  code : M
  code_lt : code < exp2 bound

namespace PresentedColoring

variable {n k : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]

def Rel (P : PresentedColoring n M) (x y i : M) : Prop :=
  PairWitnessRelation P.formula P.values x y i

def Presents (P : PresentedColoring n M) : Prop :=
  ∀ x < P.bound, ∀ y < P.bound, x < y →
    bitM P.code x = 1 → bitM P.code y = 1 →
      ∃! i : M, i < 2 ∧ P.Rel x y i

def NoConflict (P : PresentedColoring n M) : Prop :=
  ∀ x < P.bound, ∀ y < P.bound, x < y →
    bitM P.code x = 1 → bitM P.code y = 1 →
      ¬ (P.Rel x y 0 ∧ P.Rel x y 1)

def NoHomogeneous (P : PresentedColoring n M) (a : M) : Prop :=
  ¬ ∃ c : M, ∃ i < 2,
    HomogeneousSubsetSequence P.Rel P.bound P.code a c i

def map (P : PresentedColoring n M) {e : M → N}
    (he : IsSigmaElementary k e) : PresentedColoring n N where
  parameters := P.parameters
  formula := P.formula
  isPi := P.isPi
  values := e ∘ P.values
  bound := e P.bound
  code := e P.code
  code_lt := by
    rw [← he.map_exp2]
    exact (he.lt_iff _ _).mp P.code_lt

theorem Presents.noConflict {P : PresentedColoring n M} (hP : P.Presents) :
    P.NoConflict := by
  intro x hx y hy hxy hAx hAy hboth
  obtain ⟨i, _, hi⟩ := hP x hx y hy hxy hAx hAy
  have hzero : (0 : M) = i := hi 0 ⟨ExpArith.two_pos, hboth.1⟩
  have hone : (1 : M) = i := hi 1 ⟨one_lt_two, hboth.2⟩
  exact zero_ne_one (hzero.trans hone.symm)

theorem NoConflict.map {P : PresentedColoring (n + 1) M}
    (hP : P.NoConflict) {e : M → N}
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (he : IsSigmaElementary (n + 2) e) : (P.map he).NoConflict :=
  pairWitness_no_conflict_map hM0 hN0 he P.formula P.isPi
    P.values P.bound P.code hP

end PresentedColoring

end Pigeonhole_Principle
