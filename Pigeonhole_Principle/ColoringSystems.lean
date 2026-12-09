module

public import Pigeonhole_Principle.ColoringSystemFormulas
public import Pigeonhole_Principle.ColoringDomainFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

namespace PresentedColoring

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]

noncomputable def pairSystem (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) : WitnessSystem n M where
  parameters := P.parameters
  formula := (exists_pairSystemFormula.{u} P.formula P.isPi).choose
  isPi := (exists_pairSystemFormula.{u} P.formula P.isPi).choose_spec.1
  values := P.values
  bound := pairIndexBound P.bound
  code := (exists_pairSystemDomainCode hI0 P.bound P.code).choose
  code_lt := (exists_pairSystemDomainCode hI0 P.bound P.code).choose_spec.1

noncomputable def oppositeSystem (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (a : M) : WitnessSystem n M where
  parameters := P.parameters
  formula := (exists_oppositeSystemFormula.{u} P.formula P.isPi).choose
  isPi := (exists_oppositeSystemFormula.{u} P.formula P.isPi).choose_spec.1
  values := P.values
  bound := oppositeSystemBound P.bound
  code := (exists_oppositeSystemDomainCode hI0 P.bound P.code a).choose
  code_lt := (exists_oppositeSystemDomainCode hI0 P.bound P.code a).choose_spec.1

theorem pairSystem_bits (P : PresentedColoring n M) (hI0 : ModelsISigma 0 M ∅)
    (x : M) (hx : x < pairIndexBound P.bound) :
    bitM (P.pairSystem hI0).code x = 1 ↔ PairSystemDomain P.bound P.code x :=
  (exists_pairSystemDomainCode hI0 P.bound P.code).choose_spec.2 x hx

theorem oppositeSystem_bits (P : PresentedColoring n M) (hI0 : ModelsISigma 0 M ∅)
    (a x : M) (hx : x < oppositeSystemBound P.bound) :
    bitM (P.oppositeSystem hI0 a).code x = 1 ↔ OppositeSystemDomain P.bound P.code a x :=
  (exists_oppositeSystemDomainCode hI0 P.bound P.code a).choose_spec.2 x hx

theorem pairSystem_mem (P : PresentedColoring n M) (hI0 : ModelsISigma 0 M ∅) (x : M) :
    (P.pairSystem hI0).Mem x ↔ PairSystemDomain P.bound P.code x := by
  constructor
  · rintro ⟨hx, hbit⟩
    exact (P.pairSystem_bits hI0 x hx).mp hbit
  · intro h
    exact ⟨h.lt_bound hI0, (P.pairSystem_bits hI0 x (h.lt_bound hI0)).mpr h⟩

theorem oppositeSystem_mem (P : PresentedColoring n M) (hI0 : ModelsISigma 0 M ∅)
    (a x : M) :
    (P.oppositeSystem hI0 a).Mem x ↔ OppositeSystemDomain P.bound P.code a x := by
  constructor
  · rintro ⟨hx, hbit⟩
    exact (P.oppositeSystem_bits hI0 a x hx).mp hbit
  · intro h
    exact ⟨h.lt_bound hI0, (P.oppositeSystem_bits hI0 a x (h.lt_bound hI0)).mpr h⟩

theorem pairSystem_rel (P : PresentedColoring n M) (hI0 : ModelsISigma 0 M ∅)
    (x w : M) :
    (P.pairSystem hI0).Rel x w ↔ mUnpair1 w < 2 ∧
      FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.values
        (mUnpair1 x)) (mUnpair2 x)) (mUnpair1 w)) (mUnpair2 w)) :=
  (exists_pairSystemFormula.{u} P.formula P.isPi).choose_spec.2 M hI0 P.values x w

theorem oppositeSystem_rel (P : PresentedColoring n M) (hI0 : ModelsISigma 0 M ∅)
    (a x w : M) :
    (P.oppositeSystem hI0 a).Rel x w ↔
      mUnpair2 x < 2 ∧ mUnpair1 w < mUnpair1 (mUnpair2 w) ∧
      bitM (mUnpair1 x) (mUnpair1 w) = 1 ∧
      bitM (mUnpair1 x) (mUnpair1 (mUnpair2 w)) = 1 ∧
      FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.values
        (mUnpair1 w)) (mUnpair1 (mUnpair2 w))) (otherColor (mUnpair2 x)))
        (mUnpair2 (mUnpair2 w))) :=
  (exists_oppositeSystemFormula.{u} P.formula P.isPi).choose_spec.2 M hI0 P.values x w

theorem pairSystem_map_rel (P : PresentedColoring n M)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (x w : N) :
    ((P.pairSystem hM0).map he).Rel x w ↔ mUnpair1 w < 2 ∧
      FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (e ∘ P.values)
        (mUnpair1 x)) (mUnpair2 x)) (mUnpair1 w)) (mUnpair2 w)) :=
  (exists_pairSystemFormula.{u} P.formula P.isPi).choose_spec.2 N hN0 (e ∘ P.values) x w

theorem oppositeSystem_map_rel (P : PresentedColoring n M)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (a : M) (x w : N) :
    ((P.oppositeSystem hM0 a).map he).Rel x w ↔
      mUnpair2 x < 2 ∧ mUnpair1 w < mUnpair1 (mUnpair2 w) ∧
      bitM (mUnpair1 x) (mUnpair1 w) = 1 ∧
      bitM (mUnpair1 x) (mUnpair1 (mUnpair2 w)) = 1 ∧
      FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (e ∘ P.values)
        (mUnpair1 w)) (mUnpair1 (mUnpair2 w))) (otherColor (mUnpair2 x)))
        (mUnpair2 (mUnpair2 w))) :=
  (exists_oppositeSystemFormula.{u} P.formula P.isPi).choose_spec.2 N hN0 (e ∘ P.values) x w

theorem pairSystem_map_mem (P : PresentedColoring n M)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (x : N) :
    ((P.pairSystem hM0).map he).Mem x ↔
      PairSystemDomain (e P.bound) (e P.code) x := by
  let φ : FOFormula 3 := pairSystemDomainFormula (.var 0) (.var 1) (.var 2)
  have hs : ∀ y < pairIndexBound P.bound,
      bitM (P.pairSystem hM0).code y = 1 ↔ FOHolds φ (Fin.snoc ![P.bound, P.code] y) := by
    intro y hy
    exact (P.pairSystem_bits hM0 y hy).trans
      (holds_pairSystemDomainFormula_iff hM0 (Fin.snoc ![P.bound, P.code] y)
        (.var 0) (.var 1) (.var 2)).symm
  have ht := he.bitmaskFormula_transfer hM0 hN0 φ
    (isSigma0_pairSystemDomainFormula _ _ _) ![P.bound, P.code]
    (pairIndexBound P.bound) (P.pairSystem hM0).code hs
  have hvec : e ∘ ![P.bound, P.code] = ![e P.bound, e P.code] := by
    ext j
    fin_cases j <;> rfl
  rw [hvec, he.map_pairIndexBound] at ht
  have htarget (y : N) (hy : y < pairIndexBound (e P.bound)) :
      bitM (e (P.pairSystem hM0).code) y = 1 ↔
        PairSystemDomain (e P.bound) (e P.code) y :=
    (ht y hy).trans
      (holds_pairSystemDomainFormula_iff hN0 (Fin.snoc ![e P.bound, e P.code] y) _ _ _)
  change (x < e (pairIndexBound P.bound) ∧
    bitM (e (P.pairSystem hM0).code) x = 1) ↔ _
  rw [he.map_pairIndexBound]
  constructor
  · rintro ⟨hx, hbit⟩
    exact (htarget x hx).mp hbit
  · intro h
    exact ⟨h.lt_bound hN0, (htarget x (h.lt_bound hN0)).mpr h⟩

theorem oppositeSystem_map_mem (P : PresentedColoring n M)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (a : M) (x : N) :
    ((P.oppositeSystem hM0 a).map he).Mem x ↔
      OppositeSystemDomain (e P.bound) (e P.code) (e a) x := by
  let φ : FOFormula 4 := oppositeSystemDomainFormula (.var 0) (.var 1) (.var 2) (.var 3)
  have hs : ∀ y < oppositeSystemBound P.bound,
      bitM (P.oppositeSystem hM0 a).code y = 1 ↔
        FOHolds φ (Fin.snoc ![P.bound, P.code, a] y) := by
    intro y hy
    exact (P.oppositeSystem_bits hM0 a y hy).trans
      (holds_oppositeSystemDomainFormula_iff hM0 (Fin.snoc ![P.bound, P.code, a] y)
        (.var 0) (.var 1) (.var 2) (.var 3)).symm
  have ht := he.bitmaskFormula_transfer hM0 hN0 φ
    (isSigma0_oppositeSystemDomainFormula _ _ _ _) ![P.bound, P.code, a]
    (oppositeSystemBound P.bound) (P.oppositeSystem hM0 a).code hs
  have hvec : e ∘ ![P.bound, P.code, a] = ![e P.bound, e P.code, e a] := by
    ext j
    fin_cases j <;> rfl
  rw [hvec, he.map_oppositeSystemBound] at ht
  have htarget (y : N) (hy : y < oppositeSystemBound (e P.bound)) :
      bitM (e (P.oppositeSystem hM0 a).code) y = 1 ↔
        OppositeSystemDomain (e P.bound) (e P.code) (e a) y :=
    (ht y hy).trans
      (holds_oppositeSystemDomainFormula_iff hN0
        (Fin.snoc ![e P.bound, e P.code, e a] y) _ _ _ _)
  change (x < e (oppositeSystemBound P.bound) ∧
    bitM (e (P.oppositeSystem hM0 a).code) x = 1) ↔ _
  rw [he.map_oppositeSystemBound]
  constructor
  · rintro ⟨hx, hbit⟩
    exact (htarget x hx).mp hbit
  · intro h
    exact ⟨h.lt_bound hN0, (htarget x (h.lt_bound hN0)).mpr h⟩

end PresentedColoring

end Pigeonhole_Principle
