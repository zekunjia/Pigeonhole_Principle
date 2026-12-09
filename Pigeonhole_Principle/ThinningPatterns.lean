module

public import Pigeonhole_Principle.CodedPairProducts
public import Mathlib.Order.Fin.Tuple

import Mathlib.Tactic.Order

@[expose] public section

namespace Pigeonhole_Principle.Thinning

variable {M : Type*} [LinearOrder M]

structure Pair (M : Type*) [LT M] where
  left : M
  right : M
  increasing : left < right

namespace Pair

@[ext] theorem ext {s r : Pair M} (hl : s.left = r.left)
    (hr : s.right = r.right) : s = r := by
  cases s
  cases r
  cases hl
  cases hr
  rfl

def In (s : Pair M) (Y : Set M) : Prop := s.left ∈ Y ∧ s.right ∈ Y

def mapOn (s : Pair M) {Y : Set M} (hs : s.In Y)
    (f : M → M) (hf : StrictMonoOn f Y) : Pair M :=
  ⟨f s.left, f s.right, hf hs.1 hs.2 s.increasing⟩

@[simp] theorem mapOn_left (s : Pair M) {Y : Set M} (hs : s.In Y)
    (f : M → M) (hf : StrictMonoOn f Y) : (s.mapOn hs f hf).left = f s.left := rfl

@[simp] theorem mapOn_right (s : Pair M) {Y : Set M} (hs : s.In Y)
    (f : M → M) (hf : StrictMonoOn f Y) : (s.mapOn hs f hf).right = f s.right := rfl

end Pair

def points (s r : Pair M) : Fin 4 → M := ![s.left, s.right, r.left, r.right]

def SamePattern (s r s' r' : Pair M) : Prop :=
  ∀ i j : Fin 4, points s r i < points s r j ↔ points s' r' i < points s' r' j

namespace SamePattern

theorem refl (s r : Pair M) : SamePattern s r s r := fun _ _ ↦ Iff.rfl

theorem symm {s r s' r' : Pair M} (h : SamePattern s r s' r') :
    SamePattern s' r' s r := fun i j ↦ (h i j).symm

theorem trans {s r s' r' s'' r'' : Pair M}
    (h : SamePattern s r s' r') (h' : SamePattern s' r' s'' r'') :
    SamePattern s r s'' r'' := fun i j ↦ (h i j).trans (h' i j)

theorem equality {s r s' r' : Pair M} (h : SamePattern s r s' r') (i j : Fin 4) :
    points s r i = points s r j ↔ points s' r' i = points s' r' j := by
  simp only [eq_iff_le_not_lt, ← not_lt, h i j, h j i]

theorem of_mapOn {Y : Set M} (s r : Pair M) (hs : s.In Y) (hr : r.In Y)
    (f : M → M) (hf : StrictMonoOn f Y) :
    SamePattern s r (s.mapOn hs f hf) (r.mapOn hr f hf) := by
  have hm (i : Fin 4) : points s r i ∈ Y := by
    fin_cases i
    · exact hs.1
    · exact hs.2
    · exact hr.1
    · exact hr.2
  have he (i : Fin 4) : points (s.mapOn hs f hf) (r.mapOn hr f hf) i =
      f (points s r i) := by
    fin_cases i <;> rfl
  intro i j
  rw [he i, he j]
  exact (hf.lt_iff_lt (hm i) (hm j)).symm

theorem common_left {a b c x y z : M} (hab : a < b) (hbc : b < c)
    (hxy : x < y) (hyz : y < z) :
    SamePattern ⟨a, b, hab⟩ ⟨a, c, lt_trans hab hbc⟩
      ⟨x, y, hxy⟩ ⟨x, z, lt_trans hxy hyz⟩ := by
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [points] <;>
    constructor <;> intro h <;> order

theorem common_right {a b c x y z : M} (hab : a < b) (hbc : b < c)
    (hxy : x < y) (hyz : y < z) :
    SamePattern ⟨a, c, lt_trans hab hbc⟩ ⟨b, c, hbc⟩
      ⟨x, z, lt_trans hxy hyz⟩ ⟨y, z, hyz⟩ := by
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [points] <;>
    constructor <;> intro h <;> order

end SamePattern

def PatternHomogeneous {Label : Type*} (F : Label → Pair M → M) (Y : Set M) : Prop :=
  ∀ (α β : Label) (s r s' r' : Pair M),
    s.In Y → r.In Y → s'.In Y → r'.In Y → SamePattern s r s' r' →
      (F α s = F β r ↔ F α s' = F β r')

theorem PatternHomogeneous.mono {Label : Type*} {F : Label → Pair M → M}
    {Y Z : Set M} (h : PatternHomogeneous F Y) (hZY : Z ⊆ Y) :
    PatternHomogeneous F Z := by
  intro α β s r s' r' hs hr hs' hr' hp
  exact h α β s r s' r' ⟨hZY hs.1, hZY hs.2⟩ ⟨hZY hr.1, hZY hr.2⟩
    ⟨hZY hs'.1, hZY hs'.2⟩ ⟨hZY hr'.1, hZY hr'.2⟩ hp

end Pigeonhole_Principle.Thinning
