module

public import Pigeonhole_Principle.ColoringSystemTotality
public import Pigeonhole_Principle.WeightedConcentration
public import Pigeonhole_Principle.HalfConcentration
public import Pigeonhole_Principle.PartitionCutoffCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

def IsOrientation (B R O : M) : Prop :=
  O < exp2 (pairIndexBound B) ∧
  ∀ x < B, ∀ y < B, bitM R x = 1 → bitM R y = 1 → x ≠ y →
    (bitM O (mPair x y) = 1 ↔ bitM O (mPair y x) ≠ 1)

def OutEdge (B R O x y : M) : Prop :=
  x < B ∧ y < B ∧ bitM R x = 1 ∧ bitM R y = 1 ∧ x ≠ y ∧
    bitM O (mPair x y) = 1

def IsBlockSequence (B R D l X : M) : Prop :=
  X < exp2 (B * D) ∧
  (∀ j < D, cardMask B (seqAt B X j) = l ∧ MaskSubset B (seqAt B X j) R) ∧
  ∀ j < D, ∀ k < D, j ≠ k → ∀ x < B,
    ¬ (bitM (seqAt B X j) x = 1 ∧ bitM (seqAt B X k) x = 1)

namespace PresentedColoring

def ofFormula {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n)
    (v : Fin p → M) (B A : M) (hA : A < exp2 B) : PresentedColoring n M :=
  ⟨p, ρ, hρ, v, B, A, hA⟩

def Witness (P : PresentedColoring n M) (x y i z : M) : Prop :=
  FOHolds P.formula (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc P.values
    (min x y)) (max x y)) i) z)

def Resolved (P : PresentedColoring n M) (B x y : M) : Prop :=
  ∃ i < 2, ∃ z < B, P.Witness x y i z

def Unresolved (P : PresentedColoring n M) (B x y : M) : Prop :=
  ¬ P.Resolved B x y

def UnresolvedEq (P : PresentedColoring n M) (B x y : M) : Prop :=
  x = y ∨ P.Unresolved B x y

def PersistentOutgoingStar (P : PresentedColoring n M) (R O x : M) : Prop :=
  ∃ i < 2, ∀ B : M, ∃ y : M, OutEdge P.bound R O x y ∧
    P.Unresolved B x y ∧ P.Rel (min x y) (max x y) i

def HasUnresolvedNeighbours (P : PresentedColoring n M) (R O B x t : M) : Prop :=
  ∃ Y < exp2 P.bound, cardMask P.bound Y = t ∧
    ∀ y < P.bound, bitM Y y = 1 → OutEdge P.bound R O x y ∧ P.Unresolved B x y

def HasWitnessedStar (P : PresentedColoring n M) (R O B x k i : M) : Prop :=
  ∃ Y < exp2 P.bound, cardMask P.bound Y = k ∧
    ∃ K Z : M, Z < exp2 (K * P.bound) ∧
      ∀ y < P.bound, bitM Y y = 1 →
        OutEdge P.bound R O x y ∧ P.Unresolved B x y ∧
          P.Witness x y i (seqAt K Z y)

def GoodBlockPoint (P : PresentedColoring n M) (R O t k x : M) : Prop :=
  (∀ B : M, P.HasUnresolvedNeighbours R O B x t) ∧
    ∃ i < 2, ∀ B : M, P.HasWitnessedStar R O B x k i

def Transitive (P : PresentedColoring n M) : Prop :=
  ∀ x < P.bound, ∀ y < P.bound, ∀ z < P.bound,
    bitM P.code x = 1 → bitM P.code y = 1 → bitM P.code z = 1 →
    x < y → y < z → ∀ i < 2, P.Rel x y i → P.Rel y z i → P.Rel x z i

def UnresolvedWidth (P : PresentedColoring n M) (B m : M) : Prop :=
  (∀ x < P.bound, bitM P.code x = 1 → P.UnresolvedEq B x x) ∧
  (∀ x < P.bound, ∀ y < P.bound, bitM P.code x = 1 → bitM P.code y = 1 →
    P.UnresolvedEq B x y → P.UnresolvedEq B y x) ∧
  (∀ x < P.bound, ∀ y < P.bound, ∀ z < P.bound,
    bitM P.code x = 1 → bitM P.code y = 1 → bitM P.code z = 1 →
    P.UnresolvedEq B x y → P.UnresolvedEq B y z → P.UnresolvedEq B x z) ∧
  ∃ A < exp2 P.bound, cardMask P.bound A ≤ m ∧
    ∀ x < P.bound, bitM A x = 1 ↔ bitM P.code x = 1 ∧
      ∀ y < x, bitM P.code y = 1 → ¬ P.UnresolvedEq B y x

def RestrictedStarHypotheses (P : PresentedColoring n M)
    (hI0 : ModelsISigma 0 M ∅) (a : M) : Prop :=
  P.Transitive ∧ (P.pairSystem hI0).HalfConcentrated ∧
    (P.oppositeSystem hI0 a).HalfConcentrated ∧
      ∀ B : M, P.UnresolvedWidth B (divM (a + 1) 2)

def StarConclusion (P : PresentedColoring n M) (N : M) : Prop :=
  ∀ R < exp2 P.bound, MaskSubset P.bound R P.code →
    ∀ O : M, IsOrientation P.bound R O → N ≤ cardMask P.bound R →
      ∃ x < P.bound, bitM R x = 1 ∧ P.PersistentOutgoingStar R O x

def BlockConclusion (P : PresentedColoring n M) (D t k l : M) : Prop :=
  ∀ R < exp2 P.bound, MaskSubset P.bound R P.code →
    ∀ O : M, IsOrientation P.bound R O → ∀ X : M,
      IsBlockSequence P.bound R D l X →
        ∃ j < D, ∀ x < P.bound, bitM (seqAt P.bound X j) x = 1 →
          P.GoodBlockPoint R O t k x

end PresentedColoring

def StarSentence {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) : Prop :=
  ∀ a : M, 2 ≤ a → ∃ N : M,
    ∀ (v : Fin p → M) (B A : M) (hA : A < exp2 B),
      let P := PresentedColoring.ofFormula ρ hρ v B A hA
      P.Presents → P.NoHomogeneous a → P.StarConclusion N

def BlockSentence {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) : Prop :=
  ∀ a : M, 2 ≤ a → ∀ t k l : M, 0 < t → 0 < k → 0 < l → ∃ D : M,
    ∀ (v : Fin p → M) (B A : M) (hA : A < exp2 B),
      let P := PresentedColoring.ofFormula ρ hρ v B A hA
      P.Presents → P.NoHomogeneous a → P.BlockConclusion D t k l

def RestrictedStarSentence (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) : Prop :=
  ∀ a : M, 2 ≤ a → ∃ N : M,
    ∀ (v : Fin p → M) (B A : M) (hA : A < exp2 B),
      let P := PresentedColoring.ofFormula ρ hρ v B A hA
      P.Presents → P.NoHomogeneous a → P.RestrictedStarHypotheses hI0 a →
        P.StarConclusion N

def RestrictedBlockSentence (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) : Prop :=
  ∀ a : M, 2 ≤ a → ∀ t k l : M, 0 < t → 0 < k → 0 < l → ∃ D : M,
    ∀ (v : Fin p → M) (B A : M) (hA : A < exp2 B),
      let P := PresentedColoring.ofFormula ρ hρ v B A hA
      P.Presents → P.NoHomogeneous a → P.RestrictedStarHypotheses hI0 a →
        P.BlockConclusion D t k l

def ModelsStar (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n), StarSentence (M := M) ρ hρ

def ModelsBlock (n : ℕ) (M : Type*) [ExpArith M] : Prop :=
  ∀ {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n), BlockSentence (M := M) ρ hρ

def ModelsRestrictedStar (n : ℕ) (M : Type*) [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) : Prop :=
  ∀ {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n), RestrictedStarSentence hI0 ρ hρ

def ModelsRestrictedBlock (n : ℕ) (M : Type*) [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) : Prop :=
  ∀ {p : ℕ} (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n), RestrictedBlockSentence hI0 ρ hρ

end Pigeonhole_Principle
